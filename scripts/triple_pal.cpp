// Independent direct tests of the three-step identity over all binary
// palindromes. Recover parent multiplicities by interval subtraction.
#include <bit>
#include <charconv>
#include <cstdint>
#include <iostream>
#include <map>
#include <stdexcept>
#include <string_view>

namespace {
using U = std::uint64_t;
U reversed(U x) {
    int zeros = std::countl_zero(x);
    x = ((x & 0x5555555555555555ULL) << 1) | ((x >> 1) & 0x5555555555555555ULL);
    x = ((x & 0x3333333333333333ULL) << 2) | ((x >> 2) & 0x3333333333333333ULL);
    x = ((x & 0x0f0f0f0f0f0f0f0fULL) << 4) | ((x >> 4) & 0x0f0f0f0f0f0f0f0fULL);
    x = ((x & 0x00ff00ff00ff00ffULL) << 8) | ((x >> 8) & 0x00ff00ff00ff00ffULL);
    x = ((x & 0x0000ffff0000ffffULL) << 16) | ((x >> 16) & 0x0000ffff0000ffffULL);
    return ((x << 32) | (x >> 32)) >> zeros;
}

// Number of free pairs, or -1 if this input width is impossible.
int exponent(U y, int width) {
    if (width <= 0)
        return -1;
    int free = 0;
    for (int w = width; w >= 2; w -= 2) {
        U place = U{1} << (w - 1);
        // Peeling q leaves twice the image of the inner w-2 digits.
        U ceiling = 2 * place - 4;
        int q = (y & 1) ? 1 : (y > ceiling ? 2 : 0);
        U cost = q * (place + 1);
        if ((w == width && q == 0) || cost > y || y - cost > ceiling)
            return -1;
        free += (q == 1 && w < width);
        y = (y - cost) / 2;
    }
    if (y == 0 && width > 1)
        return free;
    if ((width & 1) && y == 2)
        return free;
    return -1;
}

int firstReturn(U x) {
    for (int i = 1; i <= 12; ++i) {
        x += reversed(x);
        if (x == reversed(x))
            return i;
    }
    return 0;
}

void audit(int d) {
    const int half = (d + 1) / 2;
    std::map<std::pair<int, int>, U> totals;
    for (U h = U{1} << (half - 1); h < (U{1} << half); ++h) {
        U y = (h << (d - half)) | (reversed(h) & ((U{1} << (d - half)) - 1));
        U a = y + reversed(y), b = a + reversed(a), c = b + reversed(b);
        if (c == 8 * y) {
            ++totals[{exponent(y, d), exponent(y, d - 1)}];
        }
        if (d <= 13 && (d % 2 || d < 6) && exponent(y, d) >= 0 && exponent(y, d - 1) >= 0) {
            int at = firstReturn(y);
            if (!at)
                throw std::runtime_error("small palindrome survived");
            std::cout << "P " << d << " " << y << " " << at << "\n";
        }
    }
    std::cout << "D " << d << " " << (U{1} << (half - 1)) << "\n";
    for (auto [index, total] : totals)
        std::cout << "C " << d << " " << index.first << " " << index.second << " " << total << "\n";
}
} // namespace

int main(int argc, char **argv) {
    if (argc != 2)
        return 2;
    std::string_view arg = argv[1];
    int top;
    auto [p, e] = std::from_chars(arg.data(), arg.data() + arg.size(), top);
    if (e != std::errc{} || p != arg.data() + arg.size() || top < 1 || top > 56) {
        std::cerr << "Expected a maximum width in [1,56]\n";
        return 2;
    }
    for (int d = 1; d <= top; ++d)
        audit(d);
}
