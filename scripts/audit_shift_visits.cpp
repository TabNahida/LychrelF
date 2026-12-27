// Independent enumeration of palindromes before a shift. Form the
// weighted column equation, then replay both digit additions forward.
// No shared transition code, preselection by residue or visited table.
#include <algorithm>
#include <array>
#include <charconv>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <string_view>
#include <omp.h>

namespace {
struct Pair {
    int left, right, leftCode, rightCode, carryLeft, carryRight;
    bool operator==(const Pair &) const = default;
    bool closes(const Pair &q) const {
        return q.left == right && q.right == left && q.leftCode == rightCode &&
               q.rightCode == leftCode && q.carryLeft == carryRight && q.carryRight == carryLeft;
    }
};

struct Audit {
    std::array<Pair, 257> chain;
    std::uint64_t nodes = 0;
    int base, unit, silent, width;

    bool valid(Pair p, Pair q, int total, int end) const {
        for (int bit = unit >> 1; bit; bit >>= 1) {
            int x = total + bool(q.leftCode & bit);
            int y = total + bool(p.rightCode & bit);
            if ((x >= base) != bool(p.leftCode & bit) || (y >= base) != bool(q.rightCode & bit))
                return false;
            total = x + y - base * (int(x >= base) + int(y >= base));
        }
        return total == end;
    }

    void candidate(int pos, Pair p, int d) {
        if (d & silent)
            return;
        for (int v = 1; v >= 0; --v) {
            int end = p.right - p.carryRight + base * v;
            if (end < 0 || end > 2 * base - 2)
                continue;
            // unit*(p.left+q.right)+q.leftCode =
            // end + base*(p.leftCode+d) - p.rightCode.
            std::int64_t z = end + std::int64_t(base) * (p.leftCode + d) - p.rightCode;
            if (z < 0)
                continue;
            int total = int(z / unit), c = int(z % unit);
            if ((c & silent) || total < p.left || total >= base + p.left)
                continue;
            Pair q{end - base * p.carryLeft, total - p.left, c, d, 0, v};
            if (!valid(p, q, total, end))
                continue;
            for (int u = 0; u <= 1; ++u) {
                q.left = end - base * p.carryLeft + u;
                if (q.left < 0 || q.left >= base)
                    continue;
                q.carryLeft = u;
                if (p.closes(q))
                    width = std::min(width, 2 * pos + 1);
                else if (2 * pos + 2 < width)
                    walk(pos + 1, q);
            }
        }
    }

    void walk(int pos, Pair p) {
        if (pos >= int(chain.size())) {
            std::cerr << "unresolved search at base " << base << '\n';
            std::exit(1);
        }
        if (std::find(chain.begin(), chain.begin() + pos, p) != chain.begin() + pos)
            return;
        ++nodes;
        if (p.closes(p)) {
            width = std::min(width, 2 * pos);
            return;
        }
        chain[pos] = p;
        // At the first unequal output carries the incoming digit sum is
        // base-1. It stays there until the first equal incoming carries,
        // then cannot reach base-1 again in the remaining additions.
        candidate(pos, p, p.leftCode);
        int diff = p.leftCode ^ p.rightCode;
        for (int bit = 1; bit < unit; bit *= 2) {
            if (diff & bit) {
                int mask = bit;
                for (int j = bit / 2; j && (diff & j); j /= 2)
                    mask |= j;
                candidate(pos, p, p.leftCode ^ mask);
            }
        }
    }
    int shortest(int b, int m, int bit) {
        base = b;
        unit = m;
        silent = bit;
        width = 10000;
        walk(0, {1, 0, 0, 0, 1, 0});
        return width == 10000 ? 0 : width;
    }
};
} // namespace
int main(int argc, char **argv) {
    if (argc != 4)
        return 2;
    int args[3]{};
    for (int i = 1; i <= 3; ++i) {
        std::string_view s(argv[i]);
        auto parsed = std::from_chars(s.begin(), s.end(), args[i - 1]);
        if (parsed.ptr != s.end() || parsed.ec != std::errc{})
            return 2;
    }
    auto [lo, hi, n] = args;
    if (lo < 3 || lo > hi || hi > 1000000 || n < 1 || n > 64)
        return 2;
    std::uint64_t tested = 0, nodes = 0, hits = 0;
#pragma omp parallel num_threads(n) reduction(+ : tested, hits, nodes)
    {
        Audit a;
#pragma omp for schedule(dynamic, 127)
        for (int b = hi; b >= lo; --b) {
            for (int p = 2, m = 2; m <= b; ++p, m *= 2) {
                if (b == m * 2)
                    continue;
                for (int i = 1; i < p; ++i) {
                    ++tested;
                    int w = a.shortest(b, m, m >> i);
                    if (w) {
                        ++hits;
#pragma omp critical
                        { std::cout << "W " << b << ' ' << p << ' ' << i << ' ' << w << '\n'; }
                    }
                }
            }
        }
        nodes += a.nodes;
    }
    std::cout << "Z " << tested << ' ' << hits << ' ' << nodes << '\n';
}
