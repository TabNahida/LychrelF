#pragma once
#include <cstdint>

// Three additions on a retained-width base-four middle. The rolling
// word and its reverse must fit, including one carry out of either end.
namespace lychrel::quaternary {
using Wide = __uint128_t;
using U = std::uint64_t;
inline U flip(U x) {
    x = ((x & 0x3333333333333333ULL) << 2) | ((x >> 2) & 0x3333333333333333ULL);
    x = ((x & 0x0f0f0f0f0f0f0f0fULL) << 4) | ((x >> 4) & 0x0f0f0f0f0f0f0f0fULL);
    return __builtin_bswap64(x);
}
inline Wide reverse4(Wide x, int width) {
    return ((Wide(flip(U(x))) << 64) | flip(U(x >> 64))) >> (128 - 2 * width);
}
// Zero signals an undefined step. A successful result always starts with 3.
inline Wide step(Wide x, int width) {
    Wide power = Wide(1) << (2 * width);
    for (int i = 0; i < 2; ++i) {
        x += reverse4(x, width);
        if (x < power)
            return 0;
        x -= power;
    }
    x += reverse4(x, width) + 1;
    return x < power ? 3 * power + x : 0;
}
} // namespace lychrel::quaternary
