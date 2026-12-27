// Directly check every positive start in complete radix widths. Use the
// first width increase as the stopping point, without any carry grammar.
// Reverse by splitting a word in two, retaining all internal zero digits.
#include <charconv>
#include <cstdint>
#include <iostream>
#include <string_view>
#include <vector>

namespace {
using U = std::uint32_t;
using Count = std::uint64_t;
std::vector<U> reverseTable(U b, U size, U weight) {
    std::vector<U> table(size);
    for (U i = 0; i < size; ++i) {
        U x = i, z = 0;
        for (U pow = 1; pow < size; pow *= b) {
            z = b * z + x % b;
            x /= b;
        }
        table[i] = weight * z;
    }
    return table;
}

void scan(U b, U limit) {
    U low = 1, high = 1;
    for (U d = 1, begin = 1; begin <= limit / b; ++d) {
        if (d % 2)
            high *= b;
        else
            low *= b;
        const auto revLo = reverseTable(b, low, high);
        const auto revHi = reverseTable(b, high, 1);
        const U end = begin * b;
        Count hits = 0, additions = 0;
        for (U n = begin; n < end; ++n) {
            U x = n, t = 0;
            do {
                x += revLo[x % low] + revHi[x / low];
                ++t;
            } while (x < end);
            additions += t;
            if (x == Count{b} * n) {
                ++hits;
                std::cout << "X " << b << ' ' << d << ' ' << n << ' ' << t << '\n';
            }
        }
        std::cout << "D " << b << ' ' << d << ' ' << end - begin << ' ' << hits << ' ' << additions
                  << '\n';
        begin = end;
    }
}
} // namespace
int main(int argc, char **argv) {
    if (argc != 3)
        return 2;
    U x[2]{};
    for (int i = 0; i < 2; ++i) {
        std::string_view s = argv[i + 1];
        auto [p, e] = std::from_chars(s.data(), s.data() + s.size(), x[i]);
        if (e != std::errc{} || p != s.data() + s.size())
            return 2;
    }
    // end <= 2^28 and all intermediate additions are below 2*end.
    if (x[0] < 3 || x[0] > 511 || x[1] < x[0] || x[1] > (1U << 28))
        return 2;
    scan(x[0], x[1]);
}
