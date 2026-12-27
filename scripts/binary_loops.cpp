// Brute-force audit for a fixed low phase 01. Read actual digit pairs
// until a step fails or the same phase and carries reappear.
#include <algorithm>
#include <array>
#include <charconv>
#include <cstdint>
#include <iostream>
#include <stdexcept>
#include <string_view>
#include <vector>

namespace {
using Word = std::uint32_t;
using Step = std::array<std::array<std::array<int, 4>, 2>, 2>;

Step transitions() {
    Step t{};
    for (auto &x : t)
        for (auto &y : x)
            y.fill(-1);
    for (int p = 0; p < 4; ++p) {
        int c = p / 2, d = p % 2;
        for (int a = 0; a < 2; ++a)
            for (int b = 0; b < 2; ++b)
                for (int e = 0; e < 2; ++e) {
                    int x = a + b + c, y = a + b + e;
                    if (y / 2 != d)
                        continue;
                    int &out = t[x % 2][y % 2][p], q = 2 * (x / 2) + e;
                    if (out != -1 && out != q)
                        throw std::logic_error("not deterministic");
                    out = q;
                }
    }
    return t;
}

// A negative length signals an infinite walk. The first symbol is the top bit.
int length(const Step &t, Word word, int v) {
    int longest = 0;
    for (int p = 0; p < 4; ++p) {
        unsigned seen = 0;
        int q = p, i = 0;
        while (q >= 0) {
            if (i % v == 0 && i % 2 == 0) {
                unsigned bit = 1u << q;
                if (seen & bit)
                    return -1;
                seen |= bit;
            }
            int y = (word >> (v - 1 - i % v)) & 1;
            q = t[i % 2][y][q];
            if (q >= 0)
                ++i;
        }
        longest = std::max(longest, i);
    }
    return longest;
}

struct Peak {
    int n = -1;
    Word copies = 0, least = 0;
    void offer(int k, Word w) {
        if (k > n) {
            n = k;
            copies = 0;
            least = w;
        }
        if (k == n)
            ++copies;
    }
    void print() const { std::cout << " " << n << " " << copies << " " << least; }
};

void census(const Step &t, int v) {
    Word end = Word(1) << v;
    std::vector<Word> repeats;
    for (int d = 1; d < v; ++d)
        if (v % d == 0)
            repeats.push_back((end - 1) / ((Word(1) << d) - 1));
    Word total = 0, primitive = 0;
    Peak all, least;
    for (Word word = 0; word < end; ++word) {
        bool full = true;
        for (auto r : repeats)
            if (word % r == 0) {
                full = false;
                break;
            }
        int n = length(t, word, v);
        if (n < 0) {
            ++total;
            primitive += full;
        } else {
            all.offer(n, word);
            if (full)
                least.offer(n, word);
        }
    }
    std::cout << v << " " << total << " " << primitive;
    all.print();
    least.print();
    std::cout << std::endl;
}
} // namespace

int main(int argc, char **argv) try {
    if (argc != 2)
        throw std::invalid_argument("supply a maximum period from 1 to 26");
    std::string_view input(argv[1]);
    int n = 0;
    auto end = input.data() + input.size();
    auto [ptr, err] = std::from_chars(input.data(), end, n);
    if (err != std::errc{} || ptr != end || n < 1 || n > 26)
        throw std::invalid_argument("period bound");
    auto t = transitions();
    for (int v = 1; v <= n; ++v)
        census(t, v);
    return 0;
} catch (const std::exception &e) {
    std::cerr << e.what() << '\n';
    return 1;
}
