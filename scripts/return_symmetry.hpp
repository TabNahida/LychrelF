#pragma once
#include "return_cuts.hpp"

namespace lychrel::returns {
// Internal cuts of equal-length groups admit rotation and digit complement.
// The exterior root must be expanded before applying these symmetries.
using K = std::uint64_t;

template<class Packed> class CutSymmetry {
    using K = Packed;
    int parts, width, block, field, first, shift;
    K ordinary, offset, mask, even = 0, extent = 0;

    K invert(K x) const {
        // Complement every digit and both carries. U goes to b-1-U,
        // so the stored U+1 is subtracted from b+1 in each field.
        return (extent - (x & offset)) | (~x & ordinary) |
               ((x & even) << 1) | ((x >> 1) & even);
    }
    K rotate(K x) const {
        auto cycle = [&](K area, int size) {
            K y = x & area;
            return ((y >> size) | (y << (size * (parts - 1)))) & area;
        };
        return cycle(mask, 2) | cycle(ordinary, block) | cycle(offset, field);
    }

public:
    explicit CutSymmetry(const Layout &l) :
        parts(l.g), width(l.p), block(2*l.ordinary/parts), field(l.field),
        first(2*parts), shift(2*width) {
        if (width % parts || shift+parts*field > int(8*sizeof(K)))
            throw std::invalid_argument("unequal groups or excessive key width");
        mask = (K(1) << first) - 1;
        ordinary = ((K(1) << shift) - 1) ^ mask;
        offset = ((K(1) << (parts*field)) - 1) << shift;
        for (int j = 0; j < parts; ++j) {
            if (l.end[j] != (j+1)*width/parts - 1)
                throw std::invalid_argument("nonuniform overflow spacing");
            even |= K(1) << (2*j);
            extent |= K(l.b+1) << (shift+j*field);
        }
    }
    template<class F> void each(K x, F f) const {
        for (int j = 0; j < parts; ++j) {
            f(x);
            f(invert(x));
            x = rotate(x);
        }
    }
    K canonical(K x) const {
        K best = x;
        each(x, [&](K y) { best = std::min(best, y); });
        return best;
    }
};
using Symmetry = CutSymmetry<K>;
} // namespace lychrel::returns
