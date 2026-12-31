// One short reference per leg of the decimal end calculation. Store
// ceil(width/2) sums. A separate full-digit replay checks every cut,
// growth bit, mismatch position and the entire final integer.
#include "decimal_frontier.hpp"
#include "decimal_seed.hpp"
#include <algorithm>
#include <chrono>
#include <cstdint>
#include <filesystem>
#include <fstream>
#include <iostream>
#include <stdexcept>
#include <string>
#include <string_view>
#include <vector>
#if (defined(__x86_64__) || defined(__i386__)) && (defined(__GNUC__) || defined(__clang__))
#include <immintrin.h>
#define CHAIN_AVX2 1
#endif
namespace {
using namespace std;
using guard_frontier::positive;
using Byte = uint8_t;
using Clock = chrono::steady_clock;

int carry(const Byte *q, int i, int dir) {
    while (q[i] == 9)
        i += dir;
    return q[i] > 9;
}

// q[-1] is zero. Incoming high carries may need to read beyond
// the centre if the ends of the two halves are strings of nines.
int position(const Byte *q, int n, int e) {
    int c = 0, last = 0;
    for (int i = 0; i < (n + e) / 2; ++i) {
        int j = i - e;
        last = max(j + 1, last);
        while (q[last] == 9)
            ++last;
        int lo = q[i] + c, hi = q[j] + int(q[last] > 9);
        if (lo % 10 != hi % 10)
            return i;
        c = lo >= 10;
    }
    throw runtime_error("palindromic reference");
}

void scalar(const Byte *q, Byte *out, int count, int e) {
    // At a true outer edge q[-1] is zero. At an interior tile it is
    // part of the checked halo, so its carry must be propagated too.
    int lo = carry(q, -1, -1);
    for (int i = 0; i < count; i++) {
        int v = q[i] + lo;
        out[i] = v % 10;
        lo = v >= 10;
    }
    int hi = carry(q, count - e, 1);
    for (int i = count - 1; i >= 0; --i) {
        int v = q[i - e] + hi;
        out[i] += v % 10;
        hi = v >= 10;
    }
}

#ifdef CHAIN_AVX2
// Work on four groups of eight sums. In little-endian order, comparing
// the preceding group to 09..09 finds the incoming carry unless all
// eight sums are nines. Add 246 per byte so each decimal overflow
// carries into the adjacent byte. A negative signed result needs +10.
__attribute__((target("avx2"))) inline __m256i shift8(const Byte *p) {
    return _mm256_loadu_si256(reinterpret_cast<const __m256i *>(p));
}
__attribute__((target("avx2"))) inline __m256i flip(__m256i v) {
    return _mm256_shuffle_epi8(v, _mm256_setr_epi8(7, 6, 5, 4, 3, 2, 1, 0, 15, 14, 13, 12, 11, 10,
                                                   9, 8, 7, 6, 5, 4, 3, 2, 1, 0, 15, 14, 13, 12, 11,
                                                   10, 9, 8));
}
__attribute__((target("avx2"))) inline __m256i digits(__m256i v, __m256i before) {
    __m256i c = _mm256_cmpgt_epi64(before, _mm256_set1_epi8(9));
    __m256i r = _mm256_sub_epi64(_mm256_add_epi64(v, _mm256_set1_epi8(-10)), c);
    return _mm256_sub_epi8(
        r, _mm256_and_si256(_mm256_cmpgt_epi8(_mm256_setzero_si256(), r), _mm256_set1_epi8(-10)));
}
__attribute__((target("avx2"))) void paired(const Byte *q, Byte *out, int count, int e) {
    auto nine = _mm256_set1_epi8(9);
    for (int i = 0; i < count; i += 32) {
        auto left = shift8(q + i - 8), right = flip(shift8(q + i - e + 8));
        auto tie = _mm256_or_si256(_mm256_cmpeq_epi64(left, nine), _mm256_cmpeq_epi64(right, nine));
        if (_mm256_movemask_epi8(tie)) {
            // For a long run use the full, symmetrically extended word.
            for (int j = i; j < min(i + 32, count); j++) {
                int lo = q[j] + carry(q, j - 1, -1);
                int hi = q[j - e] + carry(q, j - e + 1, 1);
                out[j] = lo % 10 + hi % 10;
            }
        } else {
            auto lo = digits(shift8(q + i), left);
            auto hi = flip(digits(flip(shift8(q + i - e)), right));
            _mm256_storeu_si256(reinterpret_cast<__m256i *>(out + i), _mm256_add_epi8(lo, hi));
        }
    }
}
#endif

// For long references, work a few dozen rows at a time over each
// interval. The first interval records the growth, which is the only
// global input to the other intervals besides the old digit sums.
struct Batch {
    static constexpr int pad = 32, width = 196608, outer = 4096, rows = 96;
    static constexpr int guard = 1024, record = guard + 16;
    int bit[rows]{}, mismatch[rows]{};
    Byte rim[rows][record]{};

    static bool anchored(Byte *at) {
        for (int j = 0; j < pad; ++j)
            if (at[j] != 9)
                return true;
        return false;
    }
    bool tile(int l, int r, const Byte *q, Byte *dest, int n, int m, bool last,
              void (*add)(const Byte *, Byte *, int, int)) {
        thread_local vector<Byte> a, b;
        constexpr int halo = rows * pad;
        int start = l ? l - halo : 0, stop = r + (last ? 0 : halo);
        if (start < 0 || stop > (n + 1) / 2)
            return false;
        a.resize(stop - start + rows + 128);
        b.resize(a.size());
        auto x = a.data() + 32, y = b.data() + 32;
        fill(x - 32, x, 0);
        fill(y - 32, y, 0);
        copy(q + start, q + stop, x);
        int left = 0, right = stop - start;
        for (int t = 0; t < rows; ++t) {
            // Keep only cells for which the neighbouring carry search
            // is guaranteed to terminate inside the current valid range.
            if (l && !anchored(x + left))
                return false;
            if (!last && !anchored(x + right - pad))
                return false;
            if (last) {
                if (!anchored(x + right - 80))
                    return false;
                for (int j = right; j < right + 40; ++j)
                    x[j] = x[n - 1 - j - 2 * start];
                if (x[right + 39] == 9)
                    x[right + 40] = Byte(10 * carry(x, n - 1 - (right + 40) - 2 * start, -1));
                copy_n(x + (m - start - guard), record, rim[t]);
            }
            if (!l) {
                if (!anchored(x + 512))
                    return false;
                int e = carry(x, 0, 1);
                // A longer match uses the ordinary whole-word routine.
                int j = 0, c = 0, next = 0;
                for (; j < 512; ++j) {
                    int v = x[j] + c;
                    next = max(next, j + 1 - e);
                    while (x[next] == 9)
                        ++next;
                    if (v % 10 != (x[j - e] + int(x[next] > 9)) % 10)
                        break;
                    c = v >= 10;
                }
                if (j == 512)
                    return false;
                bit[t] = e;
                mismatch[t] = j;
            }
            int e = bit[t];
            n += e;
            if (l)
                left += pad;
            right = last ? (n + 1) / 2 - start : right - pad;
            add(x + left, y + left, right - left, e);
            swap(x, y);
        }
        copy(x + left, x + right, dest + l);
        return true;
    }

    bool calculate(const Byte *q, Byte *out, int n, int m, int jobs,
                   void (*add)(const Byte *, Byte *, int, int)) {
        if (m < outer + 32768 || (n + 1) / 2 > m + width)
            return false;
        if (!tile(0, outer, q, out, n, m, false, add))
            return false;
        int parts = (m - outer - 32768) / width + 1;
        int failed = 0;
#pragma omp parallel for num_threads(jobs) reduction(| : failed)
        for (int part = 0; part < parts; ++part) {
            int l = outer + part * width;
            bool last = part + 1 == parts;
            int r = last ? (n + 1) / 2 : l + width;
            if (!tile(l, r, q, out, n, m, last, add))
                failed = 1;
        }
        return !failed;
    }
};

void run(const string &seed, int depth, int steps, int cap, ostream &cuts, bool plain, int jobs) {
    auto add = scalar;
#ifdef CHAIN_AVX2
    if (!plain && __builtin_cpu_supports("avx2"))
        add = paired;
#else
    (void)plain;
#endif
    int n = int(seed.size());
    vector<Byte> a((n + steps + 1) / 2 + 64), b(a.size());
    Byte *q = a.data() + 8, *out = b.data() + 8;
    for (int j = 0; j < (n + 1) / 2; j++)
        q[j] = seed[j] + seed[n - 1 - j] - 2 * '0';
    guard_frontier::Frontier s(depth, cap);
    string growth(steps, '0'), first(steps + 1, ' '), word;
    vector<unsigned> hist;
    auto mark = [&](int i, int j) {
        if (j >= 52)
            throw runtime_error("mismatch exceeds one-byte format");
        first[i] = char((j < 26 ? 'A' : 'a' - 26) + j);
        if (int(hist.size()) <= j)
            hist.resize(j + 1);
        hist[j]++;
    };
    int k = 0;
    while (k < depth && seed[k] == seed[n - 1 - k])
        k++;
    if (k == depth)
        throw runtime_error("unprotected initial mismatch");
    mark(0, k);
    auto emit = [&](unsigned v, int bytes) {
        for (int j = 0; j < bytes; j++)
            cuts.put(char(v >> (8 * j)));
    };
    auto read = [&](int j) { return int(q[j]); };
    auto start = Clock::now();
    Batch batch;
    for (int i = 0; i < steps; i++) {
        if (jobs && i + Batch::rows < steps && batch.calculate(q, out, n, s.m, jobs, add)) {
            int base = s.m - Batch::guard;
            for (int z = 0; z < Batch::rows; ++z) {
                auto cell = [&](int j) {
                    if (j < base || j >= base + Batch::record)
                        throw runtime_error("unrecorded boundary");
                    return int(batch.rim[z][j - base]);
                };
                guard_frontier::reference(s, cell);
                guard_frontier::write_cut(s, cell, emit);
                growth[i + z] += batch.bit[z];
                mark(i + z + 1, batch.mismatch[z]);
                if (!s.update(cell, batch.bit[z], batch.mismatch[z] + 1))
                    throw runtime_error("unprotected tiled step");
                n += batch.bit[z];
            }
            if (i / 10000 != (i + Batch::rows) / 10000)
                cerr << i + Batch::rows << " " << n << " " << s.m << " " << s.work << " "
                     << chrono::duration<double>(Clock::now() - start).count() << endl;
            i += Batch::rows - 1;
            swap(q, out);
            guard_frontier::reference(s, read);
            continue;
        }
        guard_frontier::write_cut(s, read, emit);
        int half = (n + 1) / 2;
        for (int j = half; j < half + 40; j++)
            q[j] = j < n ? q[n - 1 - j] : 0;
        // No scalar carry search starts above half. If the reflected
        // padding ends in a nine, use an exact carry beyond the padding.
        if (q[half + 39] == 9)
            q[half + 40] = 10 * carry(q, n - 1 - (half + 40), -1);
        int e = carry(q, 0, 1);
        int j = position(q, n, e);
        growth[i] += e;
        mark(i + 1, j);
        if (!s.update(read, e, j + 1))
            throw runtime_error("unprotected step " + to_string(i + 1));
        if (i + 1 == steps) {
            word.resize(n + e);
            int c = 0;
            for (int z = 0; z < n; z++) {
                int v = q[min(z, n - 1 - z)] + c;
                word[n + e - 1 - z] = char('0' + v % 10);
                c = v >= 10;
            }
            if (e)
                word[0] = '1';
            if (c != e)
                throw runtime_error("top carry");
        }
        add(q, out, (n + e + 1) / 2, e);
        n += e;
        swap(q, out);
        guard_frontier::reference(s, read);
        if ((i + 1) % 10000 == 0)
            cerr << i + 1 << " " << n << " " << s.m << " " << s.work << " "
                 << chrono::duration<double>(Clock::now() - start).count() << endl;
    }
    cuts.flush();
    if (!cuts)
        throw runtime_error("cut write error");
    cout << "growth " << growth << "\nhits\nmismatch";
    for (auto x : hist)
        cout << " " << x;
    cout << "\nfirst " << first << "\nlast " << word << endl;
    if (!cout)
        throw runtime_error("transcript write error");
    cerr << "checked " << steps << " " << n << " " << s.m << " " << s.work << " " << s.layers
         << endl;
}
} // namespace

int main(int argc, char **argv) try {
    const string_view mode = argc >= 6 ? argv[5] : "";
    bool plain = (argc == 6 && mode == "scalar") || (argc == 7 && mode == "scalar-tiles");
    int jobs = argc == 7 && (mode == "tiles" || plain) ? positive(argv[6], 32) : 0;
    if (argc != 5 && !plain && !jobs)
        throw invalid_argument(
            "usage: decimal_chain DEPTH STEPS LIMIT NEW_CUTS "
            "[scalar|tiles THREADS|scalar-tiles THREADS] < seed");
    int depth = positive(argv[1], 50000000), steps = positive(argv[2], 100000000);
    int limit = positive(argv[3], 65536);
    string seed = orbit_digits::read_seed("-");
    if (seed.empty() || seed[0] == '0' || seed.size() < 2u * depth || seed.size() > 100000000 ||
        seed.find_first_not_of("0123456789") != string::npos)
        throw invalid_argument("bad seed or overlapping ends");
    if (filesystem::exists(argv[4]))
        throw invalid_argument("refusing to overwrite existing cuts");
    ofstream cuts(argv[4], ios::binary);
    if (!cuts)
        throw runtime_error("cannot create cuts");
    run(seed, depth, steps, limit, cuts, plain, jobs);
} catch (const exception &e) {
    cerr << e.what() << endl;
    return 1;
}
