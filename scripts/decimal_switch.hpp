// Legal changes by nine inside an even cut interval on growth.
// Apply only at even j>=2 with 2*j+3<=width. See docs/decimal-grid.md.
#pragma once
namespace decimal_switch {
// The neighbours decide whether 0, 9 or 18 has a partner.
// For all interior sums except 9 only the non-nine test is needed.
inline int by_sums(int left, int q, int right) {
    if (left == 9 || right == 9)
        return 0;
    if (q == 0)
        return left > 9 && right > 9 ? 1 : 0;
    if (q == 18)
        return left < 9 && right < 9 ? -1 : 0;
    if (q == 9) {
        if (left < 9 && right < 9)
            return 1;
        if (left > 9 && right > 9)
            return -1;
        return 0;
    }
    return q < 9 ? 1 : -1;
}
} // namespace decimal_switch
