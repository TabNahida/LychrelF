#pragma once

// Fast paired-sum arithmetic shared only by the two generators. The
// independent reader in audit_decimal_window.cpp uses decimal division.
#include <array>
#include <cstdint>

namespace decimal {
using Word = __uint128_t;
using Index = std::uint32_t;
constexpr int radix = 19, depth_limit = 25;
constexpr auto masks = [] {
    std::array<Word, depth_limit + 1> m{};
    for (int i = 1; i <= depth_limit; ++i)
        m[i] = 1 + (m[i - 1] << 5);
    return m;
}();

struct Image {
    Word sums;
    bool match;
};

// Five bits per sum, outermost first in the least significant lane. A carry
// is generated at 10..18 and propagated only through a run of nines. The
// two passes send those carries in opposite directions.
inline Image image(Word q, int k, unsigned e) {
    Word m = masks[k], last = Word(1) << (5 * (k - 1));
    Word low_bits = q & (15 * m);
    Word generate = ((q | (6 * m + low_bits)) >> 4) & m;
    Word nines = (((7 * m + low_bits) >> 4) & m) & ~generate;
    Word lo = (generate << 5) & m, hi = (generate >> 5) | (e * last);
    while (Word add = ((nines & lo) << 5) & m & ~lo)
        lo |= add;
    while (Word add = ((nines & hi) >> 5) & ~hi)
        hi |= add;
    Word left = generate | (lo & nines), right = generate | (hi & nines);
    Word x = q + lo - 10 * left;
    Word y = q + hi - 10 * right;
    if (right & 1)
        y = ((y << 5) + 1) & ((last << 5) - 1);
    return {x + y, x == y};
}
} // namespace decimal
