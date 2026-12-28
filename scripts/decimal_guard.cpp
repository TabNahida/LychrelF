// Force the first decimal mismatch of 196 past an arbitrary middle.
// Write the data needed by an independent CPU or CUDA trajectory replay.
#include "decimal_add.hpp"
#include <algorithm>
#include <bit>
#include <charconv>
#include <chrono>
#include <iostream>
#include <stdexcept>
#include <string>
#include <string_view>
#include <vector>
namespace {
using namespace std;
using namespace orbit_digits;

using U = uint64_t;
constexpr U ones = ((U(1) << 60) - 1) / 31;
static constexpr U mask(int n) { return (U(1) << (5 * n)) - 1; }
static inline unsigned carryset(U v, int n) {
    U m = ones & mask(n), z = 15 * m & v;
    U G = ((v | (6 * m + z)) >> 4) & m;
    U A = (((7 * m + z) >> 4) & m) & ~G;
    U free = m & ~A;
    return free ? ((G & (-free & free)) ? 2 : 1) : 3;
}
struct Bag {
    vector<U> table, keys;
    vector<unsigned> used;
    unsigned cap;
    Bag(unsigned k) : table(bit_ceil(k * 4u), ~0ull), cap(k) {
        keys.reserve(k * 2);
        used.reserve(k * 2);
    }
    void clear() {
        for (auto j : used)
            table[j] = ~0ull;
        keys.clear();
        used.clear();
    }
    void put(U v) {
        unsigned i = ((v * 11400714819323198485ull) >> 32) & (table.size() - 1);
        while (table[i] != ~0ull) {
            if (table[i] == v)
                return;
            i = (i + 1) & (table.size() - 1);
        }
        used.push_back(i);
        table[i] = v;
        keys.push_back(v);
    }
};
// The first m sums are exact. Each tail is one alternative for
// the next len sums after them. Never append any unsupported digits.
struct Frontier {
    int m = 0, len = 0;
    U work = 0, layers = 0;
    vector<U> tails{0};
    Bag bag;
    static constexpr int maxlen = 12;
    Frontier(int depth, int cap) : m(depth), bag(cap) {}
    template <class Read> bool update(Read q, int e, int needed) {
        int j = m - 1;
        while (j >= 0 && q(j) == 9)
            --j;
        int lc = j >= 0 && q(j) > 9;
        // bit 0 allows no incoming high carry at m, bit 1 allows one.
        int poss = 0;
        for (auto w : tails) {
            poss |= carryset(w, len);
            if (poss == 3)
                break;
        }
        if (j < 0 && poss == 3)
            return false;
        int h = poss == 3 ? min(m, j + e) : m;
        if (h < needed)
            return false;
        int r = m - h, L = len;
        int wid = min(maxlen, L + r), dist = min(wid, r);
        // Digits introduced by bringing the cut towards the ends.
        U left[2]{};
        if (r) {
            // j is the first non-nine from inside, h=j+e
            int p = j - 1;
            while (p >= 0 && q(p) == 9)
                p--;
            int c = p >= 0 && q(p) > 9;
            int a = (q(j) + c) % 10;
            c = (q(j) + c) / 10;
            for (int i = 0; i < dist; i++) {
                int low = i + e ? 9 * (1 - c) : a;
                int high = i ? 9 : q(j);
                for (int bit = 0; bit < 2; bit++)
                    left[bit] |= U(low + (high + bit) % 10) << (5 * i);
            }
        }
        bag.clear();
        work += tails.size();
        layers += len;
        int n = L;
        if (!n) {
            bag.put(left[0]);
            bag.put(left[1]);
        } else {
            U msk = mask(n), one = ones & msk, top = U(1) << (5 * (n - 1));
            int rim = q(m - 1);
            U cap = mask(wid);
            for (auto tail : tails) {
                U v = tail;
                // One five-bit lane per sum. Carries pass through nines.
                U z = 15 * one & v, G = ((v | (6 * one + z)) >> 4) & one;
                U A = (((7 * one + z) >> 4) & one) & ~G;
                U low = (G << 5) & one;
                low |= lc;
                while (U more = (A & low) << 5 & one & ~low)
                    low |= more;
                U x = v + low - 10 * (G | (low & A));
                for (int bit = 0; bit < 2; bit++) {
                    U high = (G >> 5) | (bit * top);
                    while (U more = (A & high) >> 5 & ~high)
                        high |= more;
                    U cause = G | (A & high);
                    U y = v + high - 10 * cause;
                    if (e)
                        y = ((y << 5) & msk) + (rim + int(cause & 1)) % 10;
                    U out = left[cause & 1] | (((x + y) << (5 * dist)) & cap);
                    bag.put(out);
                    if (!bit && e && !(A & top))
                        break;
                }
            }
        }
        // Losing inner information is safe only if every prefix survives.
        while (bag.keys.size() > bag.cap && wid > 0) {
            --wid;
            tails.swap(bag.keys);
            bag.clear();
            for (U w : tails)
                bag.put(w & mask(wid));
        }
        tails.swap(bag.keys);
        if (tails.empty())
            throw runtime_error("empty");
        len = wid;
        m = h;
        return true;
    }
};

int positive(string_view arg, int cap) {
    int x;
    auto [p, ec] = from_chars(arg.data(), arg.data() + arg.size(), x);
    if (ec != errc{} || p != arg.data() + arg.size() || x < 1 || x > cap)
        throw invalid_argument("argument out of range");
    return x;
}
void emit(unsigned v, int bytes) {
    for (int i = 0; i < bytes; i++)
        cout.put(char((v >> (8 * i)) & 255));
}
void study(int depth, int steps, int limit, const string &seed) {
    auto start = chrono::steady_clock::now();
    Frontier s(depth, limit);
    auto add = routine();
    int n = seed.size();
    vector<Byte> a(steps + n + 1), b(steps + n + 1);
    for (int i = 0; i < n; ++i)
        a[i] = seed[n - 1 - i] - '0';
    for (int i = 0; i < steps; i++) {
        auto q = [&](int j) { return j < n ? int(a[j]) + a[n - 1 - j] : 0; };
        // The nearest non-nine before m, and the low carry entering it.
        int p = s.m - 1;
        while (p >= 0 && q(p) == 9)
            p--;
        if (p < 0 || s.m - 1 - p > 65535)
            throw runtime_error("unresolved run of nines");
        int j = p - 1;
        while (j >= 0 && q(j) == 9)
            j--;
        emit(s.m, 4);
        emit(s.m - 1 - p, 2);
        emit(q(p), 1);
        emit(j >= 0 && q(j) > 9, 1);
        int e = add(a.data(), b.data(), n);
        int pos = 0;
        while (pos < (n + e) / 2 && b[pos] == b[n + e - 1 - pos])
            pos++;
        if (pos == (n + e) / 2 || !s.update(q, e, pos + 1))
            throw runtime_error("no certificate at step " + to_string(i + 1));
        n += e;
        a.swap(b);
        U literal = 0;
        for (int z = 0; z < s.len; z++)
            literal |= U(q(s.m + z)) << (5 * z);
        if (find(s.tails.begin(), s.tails.end(), literal) == s.tails.end())
            throw runtime_error("lost reference");
        if ((i + 1) % 100000 == 0)
            cerr << i + 1 << " " << n << " " << s.m << " " << s.work << " "
                 << chrono::duration<double>(chrono::steady_clock::now() - start).count() << endl;
    }
    cout.flush();
    if (!cout)
        throw runtime_error("write failed");
    cerr << "checked " << steps << " " << n << " " << s.m << " " << s.work << " " << s.layers
         << endl;
}
// Continue using only known outer sums, without a chosen interior.
// Subtracting the two high-side carries discards the ambiguous suffix.
void continueFixed(int m) {
    string word;
    if (!(cin >> word) || word.size() < 2u * unsigned(m) || word[0] == '0' ||
        word.find_first_not_of("0123456789") != string::npos)
        throw invalid_argument("invalid endpoint");
    vector<int> q(m), low(m), high(m + 1);
    for (int i = 0; i < m; i++)
        q[i] = word[i] + word[word.size() - i - 1] - 2 * '0';
    int maxMatch = 0, done = 0;
    // Even an indefinitely forced outer cycle is only checked to a finite bound.
    while (m && done < 100000) {
        int c = 0;
        for (int j = 0; j < m; j++) {
            int a = q[j] + c;
            low[j] = a % 10;
            c = a / 10;
        }
        int h = 0, g = 1, p = m;
        for (int j = m - 1; j >= 0; j--) {
            int a = q[j] + h, b = q[j] + g;
            if (a != b)
                p = j;
            high[j + 1] = a % 10;
            h = a / 10;
            g = b / 10;
        }
        if (h != g)
            break;
        high[0] = h;
        int fixed = p + h, first = 0;
        while (first < fixed && low[first] == high[first + 1 - h])
            ++first;
        if (first == fixed)
            break;
        maxMatch = max(first, maxMatch);
        for (int j = 0; j < fixed; j++)
            q[j] = low[j] + high[j + 1 - h];
        m = fixed;
        done++;
    }
    cout << done << " " << m << " " << maxMatch << "\n";
}
} // namespace
int main(int argc, char **argv) try {
    if (argc == 3 && string_view(argv[1]) == "--extend") {
        continueFixed(positive(argv[2], 100000));
        return 0;
    }
    if (argc == 5 && string_view(argv[1]) == "--seed") {
        string seed;
        int depth = positive(argv[2], 1000000);
        if (!(cin >> seed) || seed[0] == '0' || seed.size() > 1000000 ||
            seed.size() < 2u * unsigned(depth) ||
            seed.find_first_not_of("0123456789") != string::npos)
            throw invalid_argument("bad seed or overlapping ends");
        study(depth, positive(argv[3], 10000000), positive(argv[4], 65536), seed);
        return 0;
    }
    if (argc != 4)
        throw invalid_argument(
            "usage: decimal_guard (ZEROS | --seed DEPTH) STEPS LIMIT > cuts.bin");
    study(positive(argv[1], 10000000) + 3, positive(argv[2], 10000000), positive(argv[3], 65536),
          "196");
} catch (const std::exception &e) {
    cerr << e.what() << endl;
    return 1;
}
