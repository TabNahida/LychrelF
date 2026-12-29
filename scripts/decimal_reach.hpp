#pragma once
#include "decimal_ancestry.hpp"

namespace decimal_ancestry {
// One profile can have several carry paths. The union of their terminal
// states is deterministic, so a profile contributes to exactly one mask.
// The leading profile sum is at least 12. Its edges already exclude
// a zero leading parent sum, which could only give a sum of 0 or 1.
constexpr int options = 1 << 4;
using Masks = std::array<std::array<unsigned, options>, 19>;
inline Masks build_masks() {
    Masks masks{};
    for (unsigned q = 0; q < table.size(); ++q)
        for (int m = 1; m < options; ++m)
            for (auto edge : table[q])
                if ((m >> edge.from) & 1)
                    masks[q][m] |= 1u << edge.to;
    return masks;
}
inline const Masks masks = build_masks();
} // namespace decimal_ancestry
