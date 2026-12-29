// Ordinary carries in a base-19 tuple of decimal mirror sums.
// A transition with a changed low carry also complements the tuple.
#pragma once
#include <algorithm>
#include <array>
#include <cstdint>
#include <limits>
#include <stdexcept>
#include <vector>

namespace decimal_table {
using namespace std;
using Code = uint32_t;
using Big = uint64_t;
using Sub = vector<Code>;
using Pair = array<int, 2>;
using Layer = vector<Sub>;
constexpr Code missing = numeric_limits<Code>::max();
constexpr char word[] = "10101001010100101000100010101001001110000111000110000";

inline void require(bool ok, const char *msg) {
    if (!ok)
        throw runtime_error(msg);
}
inline Big digest(const Sub &v) {
    Big m = v.size() * 123456789;
    for (auto i : v)
        m = 2850294323162593927ull * m + i;
    return m;
}

struct Table {
    int k;
    Code n;
    using Edge = array<Code, 2>;
    vector<array<Edge, 2>> moves;
    explicit Table(int width) : k(width), n(1) {
        require(1 <= k && k <= 4, "column count");
        for (int i = 0; i < k; i++)
            n *= 19;
        moves.resize(n);
        for (Code x = 0; x < n; ++x) {
            if (x % 19 >= 9)
                continue;
            // Store the outer pair first, at the low end of a base-19 code.
            // In the canonical orientation the incoming low carry is 1
            // and the high offset is 0 on flats or 9 on growth.
            int a[4], low[4], hi[5] = {9};
            Code y = x;
            int c = 1;
            for (int i = 0; i < k; i++) {
                a[i] = y % 19;
                y /= 19;
                low[i] = (a[i] + c) % 10;
                c = (a[i] + c) / 10;
            }
            for (int bit = 0; bit < 2; bit++) {
                c = bit;
                for (int i = k - 1; i >= 0; --i) {
                    hi[i + 1] = (a[i] + c) % 10;
                    c = (a[i] + c) / 10;
                }
                require(!c, "bad root");
                for (int g = 0; g < 2; g++) {
                    Code z = 0;
                    for (int i = k - 1; i >= 0; --i)
                        z = z * 19 + hi[i + 1 - g] + low[i];
                    // Codes >= n select a change of orientation. Complement
                    // every base-19 digit before storing the next vector.
                    Code out = z % 19 == 9 ? missing : z % 19 < 9 ? z : 2 * n - 1 - z;
                    moves[x][g][bit] = out;
                }
            }
        }
    }
};

} // namespace decimal_table
