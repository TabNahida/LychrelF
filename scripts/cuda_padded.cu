// Exact search for a first palindrome of 196 0^k V 0^k 196.
// Each thread evolves one list of mirrored sums. Five bit planes
// hold up to 128 sums. The audit compares every row to ordinary host
// additions, including the width and the test for a palindrome.
#include <cuda_runtime.h>
#include <algorithm>
#include <array>
#include <charconv>
#include <chrono>
#include <iostream>
#include <fstream>
#include <stdexcept>
#include <string>
#include <string_view>
#include <vector>

namespace {
using Word = unsigned;
using Index = unsigned long long;
constexpr int capacity = 4;
constexpr Index batch = 1u << 22;
constexpr char alphabet[] = "0123456789ABCDEFGHI";

void gpu(cudaError_t status) {
    if (status != cudaSuccess)
        throw std::runtime_error(cudaGetErrorString(status));
}

struct Planes {
    Word a, b, c, d, e;

    __host__ __device__ void put(int i, Word v) {
        Word mask = 1u << (i % 32);
        a |= (v & 1) ? mask : 0;
        b |= (v & 2) ? mask : 0;
        c |= (v & 4) ? mask : 0;
        d |= (v & 8) ? mask : 0;
        e |= (v & 16) ? mask : 0;
    }

    Word get(int i) const {
        return ((a >> i) & 1) + 2 * ((b >> i) & 1) + 4 * ((c >> i) & 1) + 8 * ((d >> i) & 1) +
               16 * ((e >> i) & 1);
    }

    // Reduce the sum mod 10. e now marks columns generating a carry,
    // while a & d marks propagating columns (sum 9).
    __device__ void split() {
        e |= d & (b | c);
        d ^= e & (b | c);
        c ^= e & ~b;
        b ^= e;
    }

    __device__ void emit(Word k, Word &x, Word &y, Word &z, Word &t) const {
        x = a ^ k;
        Word m = a & k;
        t = d & ~m;
        m &= ~d;
        y = b ^ m;
        m &= b;
        z = c ^ m;
        t |= m & c;
    }

    __device__ static Word plus(Word x, Word y, Word &k) {
        Word s = x ^ y ^ k;
        k = (x & y) | (k & (x ^ y));
        return s;
    }
};

struct State {
    Planes row[capacity];
    int n;
    bool pal;
};

// Bit i of the result is the carry entering column i. cin carries
// across limbs. Generating and propagating columns are disjoint.
__device__ Word carries(Word gen, Word pass, Word &cin) {
    Word t = (pass | gen) + gen, v = t + cin;
    cin = (t < gen) | (v < t);
    return pass ^ v;
}

__device__ Word advance(Word x, Word grow, Word &prev) {
    Word v = grow ? (x << 1) | prev : x;
    prev = x >> 31;
    return v;
}

__device__ Word join(Word x, Word y, Word centre, Word mask, Word &carry, Word &difference) {
    // If an even width grows, the new middle digit is the last
    // high digit, used twice. The low half has no digit there.
    x = (x & ~centre) | (y & centre);
    difference |= (x ^ y) & mask;
    return Planes::plus(x, y, carry) & mask;
}

template <int limbs> __device__ bool step(Planes (&p)[limbs], int &n) {
    int mid = n / 2, len = (n + 1) / 2;
    Word lo[limbs], hi[limbs], k = 0, enter = 0;
#pragma unroll
    for (int i = 0; i < limbs; ++i) {
        p[i].split();
        lo[i] = carries(p[i].e, p[i].a & p[i].d, k);
        if (i == mid / 32)
            enter = (lo[i] >> (mid % 32)) & 1;
    }
    // Insert the carry at the first position beyond the stored half.
    // On odd rows the centre is consequently read with the same input
    // from either side.
    k = 0;
#pragma unroll
    for (int i = limbs - 1; i >= 0; --i) {
        Word extra = i == len / 32 ? enter << (len % 32) : 0;
        hi[i] = __brev(carries(__brev(p[i].e | extra), __brev(p[i].a & p[i].d), k));
    }
    Word grow = k, a = grow, b = 0, c = 0, d = 0, difference = 0;
    n += grow;
#pragma unroll
    for (int i = 0; i < limbs; ++i) {
        Word x, y, z, t, r, s, u, v;
        p[i].emit(lo[i], x, y, z, t);
        p[i].emit(hi[i], r, s, u, v);
        r = advance(r, grow, a);
        s = advance(s, grow, b);
        u = advance(u, grow, c);
        v = advance(v, grow, d);
        Word centre = (i == len / 32 && grow && (n & 1)) ? (1u << (len % 32)) : 0;
        int live = max((n + 1) / 2 - 32 * i, 0);
        Word mask = live >= 32 ? ~0u : (1u << live) - 1;
        Word carry = 0;
        p[i].a = join(x, r, centre, mask, carry, difference);
        p[i].b = join(y, s, centre, mask, carry, difference);
        p[i].c = join(z, u, centre, mask, carry, difference);
        p[i].d = join(t, v, centre, mask, carry, difference);
        p[i].e = carry & mask;
    }
    return difference == 0;
}

// For a search restricted to unresolved prefixes, the outside sums
// occupy the least significant base-19 places. The centre stays fastest.
struct Selection {
    Word *entries = nullptr;
    Word count = 0, radix = 1;

    __host__ __device__ Index full(int m, Index id) const {
        if (!count)
            return id;
        Index factor = m % 2 ? 10 : 1;
        Index pairs = id / factor;
        return ((pairs / count) * radix + entries[pairs % count]) * factor + id % factor;
    }
};

struct Filter {
    std::vector<Word> entries;
    Word radix = 1;

    void read(const char *path, int width) {
        std::ifstream input(path);
        if (!input)
            throw std::invalid_argument("cannot read prefix file");
        std::string s, prior;
        while (input >> s) {
            if (s.size() > 6 || 2 * int(s.size()) > width ||
                (!prior.empty() && (s.size() != prior.size() || s <= prior)))
                throw std::invalid_argument(
                    "expected sorted, equal-length prefixes fitting the middle");
            Word value = 0;
            radix = 1;
            for (char c : s) {
                auto pos = std::string_view(alphabet).find(c);
                if (pos == std::string_view::npos)
                    throw std::invalid_argument("invalid digit sum");
                value += pos * radix;
                radix *= 19;
            }
            entries.push_back(value);
            prior = s;
        }
        if (input.bad() || entries.empty())
            throw std::invalid_argument("empty or unreadable prefix file");
    }

    Selection host() {
        return {entries.data(), Word(entries.size()), radix};
    }
    Selection device() {
        Selection sel{nullptr, Word(entries.size()), radix};
        if (!entries.empty()) {
            auto bytes = entries.size() * sizeof(Word);
            gpu(cudaMalloc(&sel.entries, bytes));
            gpu(cudaMemcpy(sel.entries, entries.data(), bytes, cudaMemcpyHostToDevice));
        }
        return sel;
    }
    Index reduced(Index total) const {
        return entries.empty() ? total : total / radix * entries.size();
    }
};

template <int limbs, bool audit>
__global__ void scan(int zeros, int steps, int m, Index start, Word count, Word *best,
                     State *states, bool through, Selection sel) {
    Word id = blockIdx.x * blockDim.x + threadIdx.x;
    if (id >= count)
        return;
    Index code = sel.full(m, start + id);
    int depth = 3 + zeros, n = 2 * depth + m;
    Planes p[limbs]{};
    p[0].put(0, 7);
    p[0].put(1, 18);
    p[0].put(2, 7);
    if (m % 2) {
        int j = n / 2;
#pragma unroll
        for (int i = 0; i < limbs; ++i)
            if (i == j / 32)
                p[i].put(j, 2 * (code % 10));
        code /= 10;
    }
    for (int j = depth; j < n / 2; ++j) {
#pragma unroll
        for (int i = 0; i < limbs; ++i)
            if (i == j / 32)
                p[i].put(j, code % 19);
        code /= 19;
    }
#pragma unroll 1
    for (int t = 1; t <= steps; ++t) {
        bool pal = step(p, n);
        if constexpr (audit) {
            State &s = states[(t - 1) * count + id];
            for (int i = 0; i < limbs; ++i)
                s.row[i] = p[i];
            for (int i = limbs; i < capacity; ++i)
                s.row[i] = {};
            s.n = n;
            s.pal = pal;
        } else if (pal) {
            if (through || t == steps)
                atomicMin(best, Word(t * batch) + id);
            return;
        }
    }
}

struct Input {
    std::string profile, middle, digits;
    Input(int k, int m, Index code) {
        middle = std::string(m, '0');
        char mid = '_';
        if (m % 2) {
            mid = '0' + code % 10;
            middle[m / 2] = mid;
            code /= 10;
        }
        for (int i = 0; i < m / 2; ++i) {
            int q = code % 19;
            code /= 19;
            profile += alphabet[q];
            middle[i] = '0' + std::max(0, q - 9);
            middle[m - 1 - i] = '0' + std::min(q, 9);
        }
        profile += mid;
        std::string z(k, '0');
        digits = "196" + z + middle + z + "196";
    }

    int run(int steps, const State *s = nullptr, Word stride = 0) const {
        auto x = digits;
        int first = 0;
        for (int t = 1; t <= steps; ++t) {
            std::string y(x.size(), '0');
            int carry = 0;
            for (size_t i = 0; i < x.size(); ++i) {
                int v = x[i] - '0' + x[x.size() - 1 - i] - '0' + carry;
                y[x.size() - 1 - i] += (v % 10);
                carry = v / 10;
            }
            if (carry)
                y.insert(y.begin(), '1');
            x = std::move(y);
            bool pal = std::equal(x.begin(), x.end(), x.rbegin());
            if (pal && !first)
                first = t;
            if (s) {
                const auto &z = s[(t - 1) * stride];
                if (z.n != int(x.size()) || z.pal != pal)
                    throw std::runtime_error("different width or palindrome at " +
                                             std::to_string(t));
                for (int j = 0; j < 32 * capacity; ++j) {
                    Word v = 2 * j < z.n ? x[j] - '0' + x[z.n - 1 - j] - '0' : 0;
                    if (z.row[j / 32].get(j % 32) != v)
                        throw std::runtime_error("different sums at " + std::to_string(t));
                }
            }
        }
        return first;
    }
};

Index number(std::string_view v, Index cap) {
    Index n = 0;
    auto [p, ec] = std::from_chars(v.begin(), v.end(), n);
    if (ec != std::errc() || p != v.end() || n > cap)
        throw std::invalid_argument("invalid argument");
    return n;
}

Index size(int m) {
    Index t = m % 2 ? 10 : 1;
    for (int i = 0; i < m / 2; ++i)
        t *= 19;
    return t;
}

template <int limbs>
void launch(bool audit, bool through, int k, int steps, int m, Index a, Word actual, Word *best,
            State *states, Selection sel) {
    if (audit)
        scan<limbs, true>
            <<<(actual + 127) / 128, 128>>>(k, steps, m, a, actual, best, states, false, sel);
    else
        scan<limbs, false>
            <<<(actual + 127) / 128, 128>>>(k, steps, m, a, actual, best, nullptr, through, sel);
}

int run(int argc, char **argv) {
    bool audit = argc > 1 && std::string_view(argv[1]) == "--audit";
    bool through = argc > 1 && std::string_view(argv[1]) == "--through";
    if (audit || through) {
        --argc;
        ++argv;
    }
    const char *file = nullptr;
    if (argc > 2 && std::string_view(argv[1]) == "--prefixes") {
        file = argv[2];
        argc -= 2;
        argv += 2;
    }
    if (argc != 6 && argc != 7)
        throw std::invalid_argument("usage: cuda_padded [--audit|--through] [--prefixes FILE] "
                                    "ZEROS STEPS FIRST_M LAST_M CAP [OFFSET]");
    int k = number(argv[1], 80), steps = number(argv[2], 248);
    int begin = number(argv[3], 29), end = number(argv[4], 29);
    Index cap = number(argv[5], audit ? 2048 : size(29));
    Index start = argc == 7 ? number(argv[6], size(29)) : 0;
    Filter filter;
    if (file)
        filter.read(file, begin);
    if (!cap || !steps || begin > end || 2 * (k + 3) + end + steps > 254 ||
        start >= filter.reduced(size(begin)))
        throw std::invalid_argument("empty or unsupported interval");
    Selection sel = filter.device();
    Word *best = nullptr;
    State *states = nullptr;
    gpu(cudaMalloc(&best, sizeof(Word)));
    if (audit)
        gpu(cudaMalloc(&states, sizeof(State) * cap * steps));
    std::vector<State> cpu(audit ? cap * steps : 0);
    for (int m = begin; m <= end; ++m) {
        auto before = std::chrono::steady_clock::now();
        Index stop = std::min(filter.reduced(size(m)) - start, cap) + start;
        for (Index a = start; a < stop; a += batch) {
            Word actual = std::min(batch, stop - a);
            Word hit = ~0u;
            gpu(cudaMemset(best, 255, sizeof(Word)));
            int max_width = 2 * (k + 3) + m + steps;
            if (max_width <= 126)
                launch<2>(audit, through, k, steps, m, a, actual, best, states, sel);
            else if (max_width <= 190)
                launch<3>(audit, through, k, steps, m, a, actual, best, states, sel);
            else
                launch<4>(audit, through, k, steps, m, a, actual, best, states, sel);
            gpu(cudaGetLastError());
            gpu(cudaMemcpy(&hit, best, sizeof(Word), cudaMemcpyDeviceToHost));
            if (audit) {
                gpu(cudaMemcpy(cpu.data(), states, sizeof(State) * actual * steps,
                               cudaMemcpyDeviceToHost));
                for (Word i = 0; i < actual; ++i)
                    Input(k, m, filter.host().full(m, a + i)).run(steps, &cpu[i], actual);
            } else if (hit != ~0u) {
                int found = hit / batch;
                hit %= batch;
                if (hit >= actual || !found || found > steps || (!through && found != steps))
                    throw std::runtime_error("invalid hit");
                Index code = filter.host().full(m, a + hit);
                Input x(k, m, code);
                if (x.run(steps) != found)
                    throw std::runtime_error("wrong first hit");
                std::cout << "hit " << k << " " << found << " " << m << " " << code << " "
                          << x.profile << " " << (x.middle.empty() ? "_" : x.middle) << std::endl;
                if (!through || found == 1) {
                    gpu(cudaFree(best));
                    if (sel.entries)
                        gpu(cudaFree(sel.entries));
                    return 0;
                }
                // Through mode only reports successive improvements.
                steps = found - 1;
            }
        }
        auto secs =
            std::chrono::duration<double>(std::chrono::steady_clock::now() - before).count();
        std::cout << (audit     ? "audit"
                      : through ? "through"
                                : "checked")
                  << " " << k << " " << steps << " " << m << " " << start << " " << stop << " "
                  << secs << std::endl;
    }
    gpu(cudaFree(best));
    if (sel.entries)
        gpu(cudaFree(sel.entries));
    if (states)
        gpu(cudaFree(states));
    return 0;
}
} // namespace

int main(int argc, char **argv) {
    try {
        return run(argc, argv);
    } catch (const std::exception &e) {
        std::cerr << e.what() << '\n';
        return 2;
    }
}
