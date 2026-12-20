// Independent finite control. No carry partitions or formulas are used.
// Scan all bases through 2^20 and stop at a first hit or at floor(log2 b)+7.
#include <algorithm>
#include <array>
#include <bit>
#include <cstdint>
#include <iostream>

int main() {
    std::ios::sync_with_stdio(false);
    for (std::uint32_t base = 2; base <= (1u << 20); ++base) {
        const auto stop = std::bit_width(base) + 6u;
        // The low digit comes first. At most one extra digit per addition.
        std::array<std::uint32_t, 36> a{0,0,base-1,base-2,base-1,0,1}, tmp{};
        unsigned width = 7;
        for (unsigned t = 0; ; ++t) {
            const bool hit = std::equal(a.begin(), a.begin() + width/2, a.rbegin() + (a.size()-width));
            if (hit || t == stop) {
                std::cout << base << ' ' << (hit ? t : 0) << ' ' << width;
                for (unsigned i = width; i > 0; --i) std::cout << ' ' << a[i-1];
                std::cout << '\n';
                break;
            }
            std::uint32_t carry = 0;
            for (unsigned i = 0; i < width; ++i) {
                auto sum = a[i] + a[width-1-i] + carry;
                carry = (sum >= base);
                tmp[i] = sum - base*carry;
            }
            if (carry) tmp[width++] = 1;
            a.swap(tmp);
        }
    }
    std::cout.flush();
    return std::cout ? 0 : 1;
}
