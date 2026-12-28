#pragma once
#include <cuda_runtime.h>

namespace decimal_bcd {
using Small = unsigned;
// Little-endian BCD with a spare nibble above the live digits.
struct Digits {
    Small d[6];
    __host__ __device__ void put(int i, Small a) { d[i / 8] |= a << (4 * (i % 8)); }
    __device__ __forceinline__ static Small reverse(Small x) {
        Small r = __byte_perm(x, 0, 0x0123);
        return ((r & 0x0f0f0f0fu) << 4) | ((r >> 4) & 0x0f0f0f0fu);
    }
    template <int top> __device__ __forceinline__ void add(Small carry, int shift) {
        Small r[6], x[6], y[6], z[6], parity[7]{};
#pragma unroll
        for (int j = 0; j <= top; j++)
            r[j] = reverse(d[j]);
#pragma unroll
        for (int j = 0; j < 6; j++) {
            x[j] = d[j] + 0x66666666u;
            y[j] = j > top
                       ? 0u
                       : __funnelshift_rc(r[top - j], j < top ? r[top - j - 1] : 0u, 32 - shift);
        }
        // Bias each decimal digit by six before one multiword addition.
        // Parity at the next digit tells which biased nibbles failed to
        // carry. Subtract six from those nibbles only.
        asm("{\n\t"
            ".reg .u32 t,a,b,c,d,e,f;\n\t"
            "add.cc.u32 t, %18, 0xffffffff;\n\t"
            "addc.cc.u32 a, %6,  %12;\n\t"
            "addc.cc.u32 b, %7,  %13;\n\t"
            "addc.cc.u32 c, %8,  %14;\n\t"
            "addc.cc.u32 d, %9,  %15;\n\t"
            "addc.cc.u32 e, %10, %16;\n\t"
            "addc.u32 f, %11, %17;\n\t"
            "mov.u32 %0,a;mov.u32 %1,b;mov.u32 %2,c;\n\t"
            "mov.u32 %3,d;mov.u32 %4,e;mov.u32 %5,f;\n\t}"
            : "=r"(z[0]), "=r"(z[1]), "=r"(z[2]), "=r"(z[3]), "=r"(z[4]), "=r"(z[5])
            : "r"(x[0]), "r"(x[1]), "r"(x[2]), "r"(x[3]), "r"(x[4]), "r"(x[5]), "r"(y[0]),
              "r"(y[1]), "r"(y[2]), "r"(y[3]), "r"(y[4]), "r"(y[5]), "r"(carry));
#pragma unroll
        for (int j = 0; j <= top; j++)
            parity[j] = d[j] ^ y[j] ^ z[j];
#pragma unroll
        for (int j = 0; j <= top; j++) {
            Small no = (~__funnelshift_r(parity[j], parity[j + 1], 4)) & 0x11111111u;
            d[j] = z[j] - 6u * no;
        }
    }
    __device__ __forceinline__ Small at(int i) const {
        Small v = 0;
#pragma unroll
        for (int j = 0; j < 6; j++)
            if (i / 8 == j)
                v = d[j];
        return (v >> (4 * (i % 8))) & 15;
    }
};
} // namespace decimal_bcd
