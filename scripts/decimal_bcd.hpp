#pragma once
// Reverse-and-add witness search for inputs with at most 29 digits and at most 46 steps.
#include <algorithm>
#include <cstdint>
#include <iterator>
namespace decimal_bcd {
using B = __uint128_t;
constexpr B ones = ~B(0) / 15;

inline B reverseBCD(B v) {
    B w = (B(__builtin_bswap64(v)) << 64) | __builtin_bswap64(v >> 64);
    constexpr B mask = ~B(0) / 17;
    return ((w >> 4) & mask) | ((w & mask) << 4);
}

// Use one nibble per digit. Pre-adding six moves the decimal carry to
// the binary carry bit. Remove that six where there was no carry. The
// highest digit is initially zero and cannot generate a carry itself.
inline B sumBCD(B x, B y, unsigned carry = 0) {
    B a = x + ones * 6;
    B b = a + y + carry;
    B z = ((~(a ^ b ^ y) & ones) >> 1) | (B(1) << 127);
    return b - ((z >> 1) | (z >> 2));
}

inline uint64_t rev64(uint64_t v) {
    uint64_t w = __builtin_bswap64(v);
    constexpr uint64_t mask = UINT64_MAX / 17;
    return ((w >> 4) & mask) | ((w & mask) << 4);
}

// Long searches can outgrow 48 digits. Finish with individual digits.
inline bool finish(uint64_t a, uint64_t b, uint64_t c, int j, int target) {
    unsigned char u[96], v[96];
    uint64_t limbs[3]{a, b, c};
    for (int i = 0; i < 48; i++)
        u[i] = (limbs[i / 16] >> (4 * (i % 16))) & 15;
    auto *x = u, *y = v;
    for (int width = 48; j <= target; ++j) {
        if (std::equal(x, x + width / 2, std::reverse_iterator(x + width)))
            return true;
        int h = 0;
        for (int i = 0; i < width; ++i) {
            int z = x[i] + x[width - 1 - i] + h;
            y[i] = z % 10;
            h = z / 10;
        }
        if (h)
            y[width++] = 1;
        std::swap(x, y);
    }
    return false;
}

// Switch from two limbs to three as soon as the input fills 32 digits.
inline bool longer(uint64_t x, uint64_t h, int t, int target) {
    uint64_t z = 0;
    int shift = 64;
    constexpr uint64_t rep = UINT64_MAX / 15;
    for (; t <= target && shift > 0; t++) {
        uint64_t a = rev64(x), b = rev64(h), c = rev64(z);
        uint64_t u = shift == 64 ? b : (b << (64 - shift)) | (c >> shift);
        uint64_t v = shift == 64 ? a : (a << (64 - shift)) | (b >> shift);
        uint64_t w = shift == 64 ? 0 : a >> shift;
        if (x == u && h == v && z == w)
            return true;
        uint64_t e = x + rep * 6, f = h + rep * 6, g = z + rep * 6;
        B t0 = B(e) + u, t1 = B(f) + v + (t0 >> 64);
        uint64_t t2 = g + w + uint64_t(t1 >> 64);
        uint64_t s0 = t0, s1 = t1;
        uint64_t m0 = ~(s0 ^ e ^ u) & rep, m1 = ~(s1 ^ f ^ v) & rep, m2 = ~(t2 ^ g ^ w) & rep;
        m0 = (m0 >> 1) | (m1 << 63);
        m1 = (m1 >> 1) | (m2 << 63);
        m2 = (m2 >> 1) | (UINT64_C(1) << 63);
        x = s0 - ((m0 >> 1) | (m0 >> 2));
        h = s1 - ((m1 >> 1) | (m1 >> 2));
        z = t2 - ((m2 >> 1) | (m2 >> 2));
        shift -= 4 * ((z >> (64 - shift)) != 0);
    }
    return t <= target && finish(x, h, z, t, target);
}

inline bool hit(B x, int width, int target) {
    int shift = 128 - 4 * width;
    int t = 0;
    for (; shift > 0 && t <= target; t++) {
        B y = reverseBCD(x) >> shift;
        if (t && x == y)
            return true;
        x = sumBCD(x, y);
        shift -= 4 * ((x >> (128 - shift)) != 0);
    }
    return t <= target && longer(x, x >> 64, t, target);
}

} // namespace decimal_bcd
