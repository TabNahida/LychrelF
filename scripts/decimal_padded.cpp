// For starts 196 0^k V 0^k 196, find the shortest middle V reaching
// a palindrome at the given positive time. Keep leading middle zeros.
// Only the sums of opposite pairs of V affect the first addition.
#include <algorithm>
#include <array>
#include <bit>
#include <charconv>
#include <iterator>
#include <cstdint>
#include <iostream>
#include <stdexcept>
#include <string>
#include <string_view>
#include <vector>
#if (defined(__x86_64__) || defined(__i386__)) && (defined(__GNUC__) || defined(__clang__))
#include <immintrin.h>
#define PADDED_AVX2 1
#endif

namespace {
using namespace std;
using Digits = array<uint8_t, 256>;
constexpr char alphabet[] = "0123456789ABCDEFGHI";

int first(Digits a, int n, int limit) {
    Digits b;
    auto x = a.data(), y = b.data();
    for (int t = 1; t <= limit; t++) {
        int carry = 0;
        for (int j = 0; j < n; j++) {
            int v = x[j] + x[n - 1 - j] + carry;
            y[j] = v % 10;
            carry = v / 10;
        }
        if (carry)
            y[n++] = 1;
        int i = 0;
        while (i < n / 2 && y[i] == y[n - 1 - i])
            ++i;
        if (i == n / 2)
            return t;
        swap(x, y);
    }
    return 0;
}

constexpr int lanes = 32;
using Row = array<uint8_t, lanes>;
using Columns = array<Row, 256>;

// Ordinary base-ten additions. Lanes follow their actual width. On a
// split, finish the smaller group as individual integers from this row.
#ifdef PADDED_AVX2
__attribute__((target("avx2"))) unsigned batch(const Columns &a, int width, int limit) {
    __m256i x[256], sums[128];
    for (int j = 0; j < width; j++)
        x[j] = _mm256_loadu_si256(reinterpret_cast<const __m256i *>(a[j].data()));
    unsigned active = ~0u, answer = 0;
    const auto one = _mm256_set1_epi8(1), nine = _mm256_set1_epi8(9), ten = _mm256_set1_epi8(10);
    for (int t = 1; t <= limit; t++) {
        auto carry = _mm256_setzero_si256();
        // The carry is -1 or 0 in each lane. Compute a symmetric sum
        // once, before overwriting either of its two input digits.
        for (int j = 0; j < width; j++) {
            int r = width - 1 - j;
            if (j <= r)
                sums[j] = _mm256_add_epi8(x[j], x[r]);
            auto z = _mm256_sub_epi8(sums[min(j, r)], carry);
            carry = _mm256_cmpgt_epi8(z, nine);
            x[j] = _mm256_sub_epi8(z, carry & ten);
        }
        unsigned gains = unsigned(_mm256_movemask_epi8(carry)) & active;
        bool grow = gains == active;
        if (gains && !grow) {
            grow = popcount(gains) * 2 > popcount(active);
            unsigned rest = grow ? active ^ gains : gains;
            active ^= rest;
            for (; rest; rest &= rest - 1) {
                int l = countr_zero(rest);
                Digits z{};
                for (int j = 0; j < width; j++) {
                    Row row;
                    _mm256_storeu_si256(reinterpret_cast<__m256i *>(row.data()), x[j]);
                    z[j] = row[l];
                }
                int w = width;
                if (!grow)
                    z[w++] = 1;
                int h = equal(z.begin(), z.begin() + w / 2, make_reverse_iterator(z.begin() + w))
                            ? t
                            : 0;
                if (!h) {
                    int after = first(z, w, limit - t);
                    if (after)
                        h = t + after;
                }
                if (h && h != limit)
                    throw runtime_error("earlier palindrome");
                if (h)
                    answer |= 1u << l;
            }
        }
        if (grow)
            x[width++] = one;
        unsigned pal = active;
        for (int j = 0; pal && j < width / 2; j++)
            pal &= unsigned(_mm256_movemask_epi8(_mm256_cmpeq_epi8(x[j], x[width - 1 - j])));
        if (pal && t != limit)
            throw runtime_error("earlier palindrome");
        answer |= pal;
    }
    return answer;
}
#endif

unsigned ordinary(const Columns &a, int n, int limit, bool plain) {
#ifdef PADDED_AVX2
    if (!plain && __builtin_cpu_supports("avx2"))
        return batch(a, n, limit);
#else
    (void)plain;
#endif
    unsigned answer = 0;
    for (int i = 0; i < lanes; i++) {
        Digits z{};
        for (int j = 0; j < n; j++)
            z[j] = a[j][i];
        int h = first(z, n, limit);
        if (h && h != limit)
            throw runtime_error("earlier palindrome");
        if (h)
            answer |= 1u << i;
    }
    return answer;
}

string code(int id, int m) {
    string s(m / 2 + 1, '_');
    if (m % 2) {
        s.back() = '0' + id % 10;
        id /= 10;
    }
    for (int j = m / 2 - 1; j >= 0; j--) {
        s[j] = alphabet[id % 19];
        id /= 19;
    }
    return s;
}

// Enumerate profiles in lexicographic order. Repeat the last input
// to fill the final batch and discard any repeated hits in the output.
void enumerate(int zeros, int t, int limit, bool plain) {
    int d = 3 + zeros;
    for (int m = 0; m <= limit; m++) {
        int n = 2 * d + m, count = m % 2 ? 10 : 1;
        for (int i = 0; i < m / 2; ++i)
            count *= 19;
        Columns a{};
        for (int j : {0, n - 3}) {
            a[j].fill(6);
            a[j + 1].fill(9);
            a[j + 2].fill(1);
        }
        vector<string> hits;
        for (int block = 0; block < count; block += lanes) {
            for (int i = 0; i < lanes; i++) {
                int id = min(block + i, count - 1);
                if (m % 2) {
                    a[n / 2][i] = id % 10;
                    id /= 10;
                }
                for (int j = m / 2 - 1; j >= 0; j--) {
                    int q = id % 19;
                    id /= 19;
                    a[d + j][i] = min(q, 9);
                    a[n - 1 - d - j][i] = max(0, q - 9);
                }
            }
            unsigned mask = ordinary(a, n, t, plain);
            for (; mask; mask &= mask - 1) {
                int id = block + countr_zero(mask);
                if (id < count)
                    hits.push_back(code(id, m));
            }
        }
        cout << m << " " << count << " " << hits.size() << '\n';
        for (const string &s : hits)
            cout << s << '\n';
        if (!hits.empty())
            break;
    }
}

// Independent scalar replay of a lexicographic slice [a,b) at width m.
// Reverse the split of every middle sum. Use the literal profile code
// to construct each integer, without the batcher's column layout.
void audit(int k, int t, int m, int a, int b) {
    int count = m % 2 ? 10 : 1;
    for (int i = 0; i < m / 2; i++)
        count *= 19;
    if (a < 0 || b <= a || b > count)
        throw invalid_argument("bad interval");
    string outer = "196", pad(k, '0');
    int checked = 0;
    for (int u = a; u < b; u++) {
        string profile = code(u, m);
        string x = outer + pad + string(m, '0') + pad + outer;
        for (int j = 0; j < m / 2; j++) {
            int q = string_view(alphabet).find(profile[j]);
            x[3 + k + j] += min(q, 9);
            x[x.size() - 1 - 3 - k - j] += max(0, q - 9);
        }
        if (m % 2)
            x[x.size() / 2] = profile.back();
        Digits w{};
        transform(x.rbegin(), x.rend(), w.begin(), [](char c) { return c - '0'; });
        int h = first(w, x.size(), t);
        if (h && h != t)
            throw runtime_error("earlier palindrome");
        if (h)
            cout << profile << '\n';
        ++checked;
    }
    cout << checked << '\n';
}

int integer(string_view s) {
    int n = 0;
    auto [end, ec] = from_chars(s.data(), s.data() + s.size(), n);
    if (ec != errc() || end != s.data() + s.size())
        throw invalid_argument("expected integer");
    return n;
}
} // namespace

int main(int argc, char **argv) try {
    bool slice = argc == 7 && std::string_view(argv[4]) == "--audit";
    if (!slice && argc != 4 && !(argc == 5 && std::string_view(argv[4]) == "--scalar"))
        throw std::invalid_argument(
            "decimal_padded zeros target max_middle [--scalar | --audit start stop]");
    int k = integer(argv[1]), t = integer(argv[2]), m = integer(argv[3]);
    if (k < 0 || k > 50 || t < 1 || t > 136 || m < 0 || m > 13)
        throw std::invalid_argument("parameter outside range");
    if (slice)
        audit(k, t, m, integer(argv[5]), integer(argv[6]));
    else
        enumerate(k, t, m, argc == 5);
    if (!std::cout.flush())
        throw std::runtime_error("write error");
    return 0;
} catch (const std::exception &e) {
    std::cerr << e.what() << '\n';
    return 1;
}
