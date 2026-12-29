// Count starts, images, and their predecessors in an even-cut class.
// Read positive integers from stdin. See docs/decimal-grid.md for the eight counts.
#include "decimal_ancestry.hpp"
#include "decimal_switch.hpp"

namespace {
using namespace decimal_ancestry;

// One profile can have several carry paths. The union of their terminal
// states is deterministic, so a profile contributes to exactly one mask.
// The leading profile sum is at least 12. Its edges already exclude
// a zero leading parent sum, which could only give a sum of 0 or 1.
constexpr int options = 1 << 4;
using Masks = std::array<std::array<unsigned, options>, 19>;
Masks build_masks() {
    Masks masks{};
    for (unsigned q = 0; q < table.size(); ++q)
        for (int m = 1; m < options; ++m)
            for (auto edge : table[q])
                if ((m >> edge.from) & 1)
                    masks[q][m] |= 1u << edge.to;
    return masks;
}
const Masks masks = build_masks();

struct Support {
    std::array<mpz_class, options> row{};
    Product factor;
    Support() { row[1] = 1; }

    void advance(int q, int other, bool weighted, bool first) {
        std::array<mpz_class, options> next{};
        for (int mask = 1; mask < options; ++mask) {
            if (!row[mask])
                continue;
            for (int u : {q, other}) {
                if (u < 0)
                    continue;
                auto out = masks[u][mask];
                if (out)
                    next[out] += row[mask] * (weighted ? splits(u, first) : 1);
            }
        }
        row.swap(next);
    }
    mpz_class finish(int digit) {
        // Meet equal carries for even widths. For odd widths, the low
        // carry must have the parity of the central digit.
        unsigned good = digit < 0 ? 0b1001 : digit % 2 ? 0b1010 : 0b0101;
        mpz_class ans = 0;
        for (unsigned i = 1; i < options; ++i)
            if (i & good)
                ans += row[i];
        factor.include(ans);
        return factor.finish();
    }
};

void solve(const std::string &x) {
    if (x.size() < 2 || x.size() > 100000000 || x.front() == '0' ||
        x.find_first_not_of("0123456789") != std::string::npos)
        throw std::invalid_argument("expected 2 to 100000000 decimal digits without leading zeros");
    auto q = [&](std::size_t i) { return x[i] + x[x.size() - 1 - i] - 2 * '0'; };
    if (q(0) < 12)
        throw std::invalid_argument("outside pair must sum to at least twelve");

    Count reached, grand;
    Support support, weight;
    Product mass;
    std::size_t n = x.size(), h = 0;
    for (std::size_t j = 0; j < n / 2; ++j) {
        int a = q(j), b = -1;
        if (j >= 2 && j % 2 == 0 && 2 * j + 3 <= n) {
            int dir = decimal_switch::by_sums(q(j - 1), a, q(j + 1));
            if (dir) {
                b = a + 9 * dir;
                ++h;
            }
        }
        mass.include(b < 0 ? splits(a, j == 0) : 11);
        reached.advance(a, j == 0, false, b);
        grand.advance(a, j == 0, true, b);
        support.advance(a, b, false, j == 0);
        weight.advance(a, b, true, j == 0);
        if (j % 16 == 15) {
            reached.reduce();
            grand.reduce();
            normalize(support.row, support.factor);
            normalize(weight.row, weight.factor);
        }
    }
    int middle = n % 2 ? x[n / 2] - '0' : -1;
    mpz_class m = mass.finish(), s = support.finish(middle), u = weight.finish(middle);
    auto a = reached.finish(middle), b = grand.finish(middle);
    mpz_class images = mpz_class(1) << h;
    if (s > a || a > u || u > m || a > b || s > images || (s == 0) != (b == 0))
        throw std::logic_error("inconsistent class counts");
    std::cout << m << '\n'
              << s << '\n'
              << u << '\n'
              << a << '\n'
              << b << '\n'
              << m - a << '\n'
              << m - u << '\n'
              << images - s << '\n';
}
} // namespace

int main() try {
    std::string x;
    bool found = false;
    while (std::cin >> x) {
        solve(x);
        found = true;
    }
    if (!found || !std::cin.eof() || std::cin.bad())
        throw std::runtime_error("expected decimal input");
    std::cout.flush();
    if (!std::cout)
        throw std::runtime_error("write error");
} catch (const std::exception &e) {
    std::cerr << e.what() << '\n';
    return 1;
}
