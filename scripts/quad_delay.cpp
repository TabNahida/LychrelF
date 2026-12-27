// Shortest possible delay-nine inputs. QuadFilter.lean supplies the
// necessary six sums. Each class coalesces after one ordinary addition.
#include <algorithm>
#include <array>
#include <cstdint>
#include <iostream>
#include <string>

namespace {
using namespace std;
using Wide = __uint128_t;
using U = uint64_t;
constexpr int max_width = 28;
constexpr int rounds = 22;
static_assert(2 * (max_width + rounds) <= 128);
constexpr int prefix[] = {6, 3, 4, 2, 4};
U flip(U x) {
    x = ((x & 0x3333333333333333ULL) << 2) | ((x >> 2) & 0x3333333333333333ULL);
    x = ((x & 0x0f0f0f0f0f0f0f0fULL) << 4) | ((x >> 4) & 0x0f0f0f0f0f0f0f0fULL);
    return __builtin_bswap64(x);
}
Wide reverse4(Wide x, int width) {
    return ((Wide(flip(U(x))) << 64) | flip(U(x >> 64))) >> (128 - 2 * width);
}
// Zero signals an undefined step. A successful result always starts with 3.
Wide step(Wide x, int width) {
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

struct Count {
    int m;
    U classes = 0, inputs = 0, through_eight = 0, survivors = 0;
    void trial(U origin, U weight) {
        ++classes;
        inputs += weight;
        Wide x = origin;
        for (int i = 0; i < rounds; ++i) {
            x = step(x, m + i);
            if (!x || (i < 8 && !(x & 3)))
                return;
            if (i == 7)
                ++through_eight;
        }
        ++survivors;
        // Output the least 10 C 00 in this class and its multiplicity.
        U n = (U(1) << (2 * m + 6)) + (origin << 4);
        cout << "H " << m + 4 << " " << n << " " << weight << "\n";
    }
    void scan(int i, U w, U weight) {
        if (i == m / 2) {
            for (int d = 0; d < (m % 2 ? 4 : 1); d++)
                trial(w + (U(d) << (2 * i)), weight);
            return;
        }
        int lo = i < 5 ? prefix[i] : (i == 5 ? 5 : 0);
        int hi = i < 5 ? prefix[i] : 6;
        for (int s = lo; s <= hi; ++s) {
            int a = max(s - 3, 0), b = min(s, 3);
            U y = w + (U(a) << (2 * (m - i - 1))) + (U(b) << (2 * i));
            scan(i + 1, y, weight * (b - a + 1));
        }
    }
};
} // namespace
int main() {
    for (int m = 12; m <= max_width; ++m) {
        Count c{m};
        c.scan(0, 0, 1);
        cout << "D " << m + 4 << " " << c.classes << " " << c.inputs << " " << c.through_eight
             << " " << c.survivors << "\n";
    }
}
