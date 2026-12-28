// For a decimal word x count y of the same width with T(y)=T(x).
// Count the y with at least one same-width parent separately, and count
// every such parent. Output four nonnegative decimal integers per line.
#include <gmpxx.h>
#include <algorithm>
#include <array>
#include <cstdint>
#include <iostream>
#include <map>
#include <stdexcept>
#include <string>
#include <vector>

namespace {
struct Edge {
    unsigned from, to, sum;
};

auto build() {
    std::array<std::vector<Edge>, 19> t;
    for (unsigned s = 0; s < 4; s++) {
        for (unsigned h = 0; h < 2; h++) {
            for (unsigned r = 0; r < 19; r++) {
                unsigned x = r + h, y = r + (s & 1);
                if (x / 10 == s / 2)
                    t[x % 10 + y % 10].push_back({s, 2 * h + y / 10, r});
            }
        }
    }
    return t;
}
const auto table = build();

unsigned splits(unsigned s, bool first) { return std::min(s + 1 - unsigned(first), 19 - s); }

// Most rows have a common factor. Removing and batching these factors
// avoids millions of multiplications involving million-digit integers.
struct Product {
    std::map<mpz_class, unsigned long> powers;
    void include(const mpz_class &f) {
        if (f != 1)
            ++powers[f];
    }
    mpz_class finish() const {
        std::vector<mpz_class> tree;
        for (auto &[p, m] : powers) {
            if (p == 0)
                return 0;
            mpz_class v;
            mpz_pow_ui(v.get_mpz_t(), p.get_mpz_t(), m);
            tree.push_back(std::move(v));
        }
        if (tree.empty())
            return 1;
        while (tree.size() > 1) {
            auto n = tree.size();
            for (std::size_t i = 1; i < n; i += 2)
                tree[i / 2] = tree[i - 1] * tree[i];
            if (n % 2)
                tree[n / 2] = std::move(tree.back());
            tree.resize((n + 1) / 2);
        }
        return tree[0];
    }
};

struct Count {
    std::array<mpz_class, 4> row{1, 0, 0, 0};
    Product factor;
    void advance(int s, bool first, bool weighted) {
        std::array<mpz_class, 4> next{};
        for (auto [i, j, r] : table[s]) {
            if (first && !r)
                continue;
            next[j] += row[i] * (weighted ? splits(r, first) : 1);
        }
        row.swap(next);
    }
    void reduce() {
        mpz_class g = 0;
        for (auto &x : row) {
            mpz_gcd(g.get_mpz_t(), g.get_mpz_t(), x.get_mpz_t());
            if (g == 1)
                return;
        }
        if (!g)
            return;
        factor.include(g);
        for (auto &x : row)
            mpz_divexact(x.get_mpz_t(), x.get_mpz_t(), g.get_mpz_t());
    }
    mpz_class finish(int digit) {
        mpz_class total = 0;
        for (int s = 0; s < 4; s++) {
            int hi = s / 2, lo = s % 2;
            if (digit < 0 ? hi == lo : digit % 2 == lo)
                total += row[s];
        }
        factor.include(total);
        return factor.finish();
    }
};
void solve(const std::string &x) {
    if (x.empty() || x.size() > 100000000 || x.front() == '0' ||
        x.find_first_not_of("0123456789") != std::string::npos)
        throw std::invalid_argument(
            "expected a positive decimal word of at most one hundred million digits");
    Product parents;
    Count reached, grand;
    std::size_t n = x.size();
    for (std::size_t i = 0; i < n / 2; i++) {
        int s = x[i] + x[n - 1 - i] - 2 * '0';
        parents.include(splits(s, i == 0));
        reached.advance(s, i == 0, false);
        grand.advance(s, i == 0, true);
        if (i % 8 == 7) {
            reached.reduce();
            grand.reduce();
        }
    }
    int middle = n % 2 ? x[n / 2] - '0' : -1;
    mpz_class a = parents.finish(), b = reached.finish(middle), c = grand.finish(middle);
    if (a < b || b > c || ((b == 0) != (c == 0)))
        throw std::logic_error("inconsistent counts");
    std::cout << a << " " << b << " " << a - b << " " << c << '\n';
}
} // namespace
int main() try {
    std::string x;
    while (std::cin >> x)
        solve(x);
    if (!std::cin.eof() || std::cin.bad())
        throw std::runtime_error("read error");
    std::cout.flush();
    if (!std::cout)
        throw std::runtime_error("write error");
} catch (const std::exception &e) {
    std::cerr << e.what() << "\n";
    return 1;
}
