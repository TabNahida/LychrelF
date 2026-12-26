#pragma once

// Unquotiented exterior circuits in decimal. A growing word of total
// width g can supply only periods <= g at either end of its first phase.
// The two ends together have period dividing lcm(a,b) with a+b <= g,
// or a common period dividing g when there is only one growing block.
#include <algorithm>
#include <numeric>
#include <set>
#include <stdexcept>
#include <string>
#include <vector>

namespace strips {
inline int bound(int g) {
    int result = g;
    for (int a = 1; a < g; ++a)
        for (int b = 1; a + b <= g; ++b)
            result = std::max(result, std::lcm(a, b));
    return result;
}

// Decode one raw circuit in the forward solver. A deferred H offset in
// the next cut equals q - 10*h. Its low carry and the previous incoming
// bit resolve the possible ambiguity between q and q+10.
using Word = __uint128_t;
inline void test(const std::string &bits, int growth, const std::vector<Word> &trail,
                 std::set<std::string> &neutral) {
    const int p = bits.size(), r = trail.size();
    if (std::all_of(trail.begin(), trail.end(), [&](Word x) { return x == trail[0]; })) {
        std::string c;
        Word state = trail[0];
        for (char mode : bits) {
            int v = state & (mode == '1' ? 31 : 3);
            int d = v & 1;
            if (v != (mode == '1' ? 21 * d : 2 - d))
                throw std::logic_error("unexpected stationary cut at " + bits);
            c += char('0' + d);
            state >>= mode == '1' ? 5 : 2;
        }
        neutral.insert(bits + " " + c);
        return;
    }
    // A temporal rotation might move the designated returning phase.
    // Show that the low digits at *each* phase require more than g places.
    std::vector<std::string> low(p);
    for (int j = 0; j < r; ++j) {
        Word u = trail[j], v = trail[(j + 1) % r];
        int q = 0;
        // The last row is H. Recover its output sum first.
        int off = 2 * p + 3 * growth - 5;
        int z = int(v >> (off + 1)) - 1, c = (u >> off) & 1;
        int x = (z + c + 10) % 10;
        int next = (v >> off) & 1;
        int h = (x + 10 * next - z - c) / 10;
        q = x + int(u >> (off + 1)) - 1 + h;
        int first = q;
        for (int i = 0; i < p; ++i) {
            bool add = bits[i] == '1';
            int m = add ? 31 : 3;
            int a = int((u & m) >> 1), A = int((v & m) >> 1);
            int B = v & 1, d = u & 1;
            int X = q + d - 10 * B;
            int carry = add ? q + 1 - A : 0;
            int Y = add ? a - 1 + carry / 10 : q - 10 * a + A;
            if ((carry != 0 && carry != 10) || std::min(X, Y) < 0 || std::max(X, Y) > 9)
                throw std::logic_error("inconsistent raw circuit");
            low[i] += char('0' + X);
            q = X + Y;
            u >>= add ? 5 : 2;
            v >>= add ? 5 : 2;
        }
        if (q != first)
            throw std::logic_error("broken temporal circuit");
    }
    for (const auto &w : low)
        for (int j = 1; j <= std::min(r, growth); ++j)
            if (w.substr(j) + w.substr(0, j) == w)
                throw std::logic_error("short low word at " + bits + " " + w);
}
} // namespace strips
