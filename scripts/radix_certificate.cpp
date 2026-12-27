// Test the finite equality and its consecutive repetitions by ordinary
// integer arithmetic alone. No prefix or carry restrictions are used.
#include <bit>
#include <charconv>
#include <cstdint>
#include <iostream>
#include <limits>
#include <stdexcept>
#include <string_view>

namespace {
using U = std::uint64_t;
constexpr unsigned bits = std::numeric_limits<U>::digits;

// A table entry includes leading zeros at the fixed block width.
template <unsigned R> struct Radix {
    static constexpr U b = 1ULL << R;
    static constexpr unsigned group = 12 / R;
    static constexpr unsigned stride = group * R;
    static constexpr unsigned size = 1 << stride;
    U block[size]{};
    Radix() {
        for (unsigned a = 0; a < size; ++a)
            for (unsigned j = 0; j < group; ++j)
                block[a] = (block[a] << R) | ((a >> (j * R)) & (b - 1));
    }

    U reverse(U x, unsigned d) const {
        U y = 0;
        while (d > group) {
            y = (y << stride) | block[x & (size - 1)];
            x >>= stride;
            d -= group;
        }
        return (y << (R * d)) | (block[x] >> ((group - d) * R));
    }

    unsigned shifts(U x, unsigned d) const {
        unsigned done = 0;
        for (;;) {
            if (R * (d + 1) >= bits)
                throw std::overflow_error("shift bound exceeded");
            U target = b * x;
            for (unsigned j = 0; j <= R; ++j) {
                unsigned width = (std::bit_width(x) + R - 1) / R;
                x += reverse(x, width);
                // All subsequent terms are strictly larger.
                if (x >= target && j < R)
                    return done;
            }
            if (x != target)
                return done;
            ++done;
            ++d;
        }
    }

    void scan(unsigned limit) const {
        for (unsigned d = 1; d <= limit; ++d) {
            U start = U{1} << (R * (d - 1)), stop = start * b;
            for (U x = start; x < stop; ++x) {
                unsigned n = shifts(x, d);
                if (n)
                    std::cout << "X " << R << " " << d << " " << x << " " << n << "\n";
            }
            std::cout << "D " << R << " " << d << " " << (stop - start) << "\n";
        }
    }
};
} // namespace

int main(int argc, char **argv) {
    if (argc != 3)
        return 2;
    unsigned p[2] = {};
    for (int i = 0; i < 2; ++i) {
        std::string_view a = argv[i + 1];
        auto [q, e] = std::from_chars(a.data(), a.data() + a.size(), p[i]);
        if (e != std::errc{} || q != a.data() + a.size())
            return 2;
    }
    if (!p[0] || p[0] > 4 || !p[1] || p[1] > 32 / p[0])
        return 2;
    switch (p[0]) {
    case 1:
        Radix<1>().scan(p[1]);
        break;
    case 2:
        Radix<2>().scan(p[1]);
        break;
    case 3:
        Radix<3>().scan(p[1]);
        break;
    case 4:
        Radix<4>().scan(p[1]);
        break;
    }
}
