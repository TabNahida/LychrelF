#pragma once
#include <cstdint>
#if (defined(__x86_64__) || defined(__i386__)) && (defined(__GNUC__) || defined(__clang__))
#include <immintrin.h>
#define LYCHRELF_AVX2 1
#endif

namespace orbit_digits {
using Byte = std::uint8_t;
using Index = std::uint32_t;

// Least significant digit first. Even the scalar fallback uses two buffers.
inline int tail(const Byte *in, Byte *out, Index i, Index n, int carry) {
    for (; i < n; ++i) {
        int d = in[i] + in[n - i - 1] + carry;
        carry = d >= 10;
        out[i] = d - 10 * carry;
    }
    if (carry)
        out[n] = 1;
    return carry;
}
inline int plain(const Byte *in, Byte *out, Index n) { return tail(in, out, 0, n, 0); }

#ifdef LYCHRELF_AVX2
__attribute__((target("avx2"))) inline int packed(const Byte *in, Byte *out, Index n) {
    const __m256i rev = _mm256_setr_epi8(15, 14, 13, 12, 11, 10, 9, 8, 7, 6, 5, 4, 3, 2, 1, 0, 15,
                                         14, 13, 12, 11, 10, 9, 8, 7, 6, 5, 4, 3, 2, 1, 0);
    const __m256i group =
        _mm256_setr_epi32(0, 0, 0x1010101, 0x1010101, 0x2020202, 0x2020202, 0x3030303, 0x3030303);
    const __m256i bits = _mm256_set1_epi64x(0x8040201008040201ULL);
    const __m256i nine = _mm256_set1_epi8(9), ten = _mm256_set1_epi8(10);
    Index i = 0;
    std::uint64_t carry = 0;
    for (; i + 32 <= n; i += 32) {
        auto lo = _mm256_loadu_si256(reinterpret_cast<const __m256i *>(in + i));
        auto hi = _mm256_loadu_si256(reinterpret_cast<const __m256i *>(in + n - i - 32));
        hi = _mm256_shuffle_epi8(_mm256_permute2x128_si256(hi, hi, 1), rev);
        auto s = _mm256_add_epi8(lo, hi);
        // Generate on >9, propagate only on 9. In the binary addition
        // of P and the shifted G, a carry cannot coincide with a set G
        // at the next position. XOR removes the original P bits.
        std::uint64_t p = Index(_mm256_movemask_epi8(_mm256_cmpeq_epi8(s, nine)));
        std::uint64_t g = Index(_mm256_movemask_epi8(_mm256_cmpgt_epi8(s, nine)));
        std::uint64_t c = ((2 * g + carry) + p) ^ p;
        carry = c >> 32;
        auto b = _mm256_shuffle_epi8(_mm256_set1_epi32(int(Index(c))), group);
        auto inc = _mm256_cmpeq_epi8(_mm256_and_si256(b, bits), bits);
        auto r = _mm256_sub_epi8(s, inc);
        auto value = _mm256_sub_epi8(r, _mm256_and_si256(ten, _mm256_cmpgt_epi8(r, nine)));
        _mm256_storeu_si256(reinterpret_cast<__m256i *>(out + i), value);
    }
    return tail(in, out, i, n, int(carry));
}
#endif

inline auto routine(bool scalar = false) {
#ifdef LYCHRELF_AVX2
    if (!scalar && __builtin_cpu_supports("avx2"))
        return packed;
#endif
    return plain;
}
} // namespace orbit_digits
