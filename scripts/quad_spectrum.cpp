// One four-digit periodic interior, eight alternating ordinary and
// growing steps. Enumerate all cyclic carry words in all bases at once.
// See docs/quad-spectrum.md. The output contains no exterior assertions.
#include <algorithm>
#include <array>
#include <bit>
#include <cstdint>
#include <iostream>
#include <limits>
#include <numeric>
#include <stdexcept>
#include <vector>

namespace {
using I = std::int64_t;
using V = std::array<I, 4>;
constexpr I infinity = std::numeric_limits<I>::max();

int bit(int mask, int column) { return mask >> (column % 4) & 1; }
V pair_sums(V v, int axis) {
    V z{};
    for (int i = 0; i < 4; i++)
        z[i] = v[i] + v[(axis - i + 4) % 4];
    return z;
}

struct Interval {
    I lo = 1, hi = infinity;
    // Intersect with a*x + b >= 0 on positive integers.
    bool require(I a, I b) {
        if (a == 0)
            return b >= 0;
        if (a > 0) {
            if (b < 0)
                lo = std::max(lo, (-b + a - 1) / a);
        } else if (b < 0)
            return false;
        else
            hi = std::min(hi, b / (-a));
        return lo <= hi;
    }
};

struct Search {
    std::array<int, 8> carries{};
    std::array<std::vector<int>, 4> masks;
    int visited = 0, emitted = 0;
    Search() {
        for (int axis = 0; axis < 4; axis++) {
            for (int k = 0; k < 16; k++) {
                bool ok = true;
                for (int i = 0; i < 4; i++) {
                    int j = (axis + 4 - i) % 4;
                    if (bit(k, i) == bit(k, j))
                        continue;
                    // Equal sums but unequal outgoing bits force a sum b-1.
                    if (bit(k, i) != bit(k, i + 3) || bit(k, j) != bit(k, j + 3))
                        ok = false;
                }
                if (ok)
                    masks[axis].push_back(k);
            }
        }
    }

    void report(I C, I S, I H) {
        visited++;
        if (C <= 0 || C >= 1020)
            return;
        // n=b-1=d^2 x and the block sum is D=F x.
        I d = 255 / std::gcd(C, I(255)), j = C / (255 / d);
        I n = d * d, F = j * d, A = 160 * F - S * n;
        // The first pair sum is a=(A x+H)/65.
        I common = std::gcd(A, I(65));
        if (H % common != 0)
            return;
        I mod = 65 / common, u = 0;
        while ((A * u + H) % 65)
            ++u;
        if (2 * A == 65 * F && H == 0)
            return;

        // Keep 65 times the slopes and intercepts of all four pair sums.
        V aa{A, 65 * F - A, 65 * F - A, A}, bb{H, -H, -H, H};
        const auto aa0 = aa, bb0 = bb;
        Interval range;
        for (int t = 0; t < 8; t++) {
            for (int i = 0; i < 4; i++) {
                int c = bit(carries[t], i), k = bit(carries[t], i + 3);
                aa[i] -= 65 * n * c;
                bb[i] += 65 * (k - c);
                if (!range.require(aa[i], bb[i]) || !range.require(65 * n - aa[i], -bb[i]))
                    return;
            }
            int axis = (3 + (t + 1) / 2) % 4;
            aa = pair_sums(aa, axis);
            bb = pair_sums(bb, axis);
        }
        if (aa != aa0 || bb != bb0)
            throw std::logic_error("affine closure");
        I first = range.lo + (u + mod - range.lo % mod) % mod;
        if (first > range.hi)
            return;
        if (2 * (A * first + H) == 65 * F * first)
            first += mod;
        if (first > range.hi)
            return;
        if (range.hi != infinity)
            throw std::logic_error("finite progression");
        I scale = 2 * A - 65 * F;
        if (scale != 0 && 2 * H % scale == 0) {
            I x = -2 * H / scale;
            if (x >= first && x % mod == u)
                throw std::logic_error("missing interior point");
        }
        for (int k : carries)
            std::cout << "0123456789abcdef"[k];
        std::cout << " " << C << " " << S << " " << H << " " << first * n << " " << mod * n << "\n";
        emitted++;
    }
    void visit(int t, V a, V h, I C) {
        if (t == 8) {
            report(C, a[0], h[0]);
            return;
        }
        int axis = (3 + t / 2) % 4, r = (axis + (t & 1)) % 4;
        for (int k : masks[axis]) {
            carries[t] = k;
            V A = a, H = h;
            for (int i = 0; i < 4; i++) {
                int c = bit(k, i);
                A[i] += c;
                H[i] += bit(k, i + 3) - c;
            }
            visit(t + 1, pair_sums(A, r), pair_sums(H, r), 2 * C + std::popcount(unsigned(k)));
        }
    }
};
} // namespace
int main() {
    Search s;
    s.visit(0, {}, {}, 0);
    std::cerr << s.visited << " tested, " << s.emitted << " progressions\n";
}
