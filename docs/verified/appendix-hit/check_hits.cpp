// Direct enumeration as a regression test for the column rules.
#include <array>
#include <cstdint>
#include <iostream>
#include <stdexcept>
using u32 = std::uint32_t;
constexpr u32 limit = 1100000;
constexpr std::array<std::array<u32, 256>, 3> transitions() {
  std::array<std::array<u32, 256>, 3> t{};
  for (u32 d = 0; d <= 2; ++d)
    for (u32 mask = 0; mask < 256; ++mask)
      for (u32 s = 0; s < 8; ++s)
        if ((mask >> s) & 1)
          for (u32 v = 0; v < 8; ++v)
            if (d + s / 4 == 2 * (v / 4) + s % 2 &&
                d + v / 2 % 2 == 2 * (s / 2 % 2) + v % 2)
              t[d][mask] |= 1u << v;
  return t;
}
u32 backwards(u32 n, u32 b) {
  u32 r = 0;
  for (; n; n /= b)
    r = r * b + n % b;
  return r;
}
int main() {
  constexpr auto step = transitions();
  for (u32 b = 2; b <= 64; ++b) {
    std::array<u32, 32> d{};
    for (u32 k = 1, bottom = 1; bottom <= limit / b; ++k, bottom *= b) {
      u32 flat = 0, tall = 0;
      for (u32 n = bottom; n < bottom * b; ++n) {
        u32 x = n;
        for (u32 j = 0; j < k; ++j) {
          d[j] = x % b;
          x /= b;
        }
        bool a = true, c = true;
        u32 mask = 1u << 3;
        for (u32 j = 0; j < k; ++j) {
          u32 q = d[j] + d[k - 1 - j];
          a &= q < b;
          c &= q == 0 || q == b + 1;
          if (b == 2)
            mask = step[q][mask];
        }
        // Any path reaching zero on zero padding has a simple
        // suffix of at most seven edges, then it can stay there.
        if (b == 2) {
          for (int i = 0; i < 8; ++i)
            mask = step[0][mask];
          c = mask & 1;
        }
        const u32 sum = n + backwards(n, b);
        const bool hit = sum == backwards(sum, b), grow = sum >= bottom * b;
        if (a != (hit && !grow) || c != (hit && grow)) {
          std::cerr << "mismatch b=" << b << " n=" << n << '\n';
          return 1;
        }
        flat += a;
        tall += c;
      }
      std::cout << b << ',' << k << ',' << bottom * (b - 1) << ',' << flat
                << ',' << tall << '\n';
    }
  }
}
