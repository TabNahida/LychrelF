// Carry transfers for parents at a fixed decimal width.
#pragma once
#include <gmpxx.h>
#include <algorithm>
#include <array>
#include <cstdint>
#include <iostream>
#include <map>
#include <stdexcept>
#include <string>
#include <vector>

namespace decimal_ancestry {
struct Edge {
    unsigned from, to, sum;
};

inline auto build() {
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
inline const auto table = build();

inline unsigned splits(unsigned s, bool first) { return std::min(s + 1 - unsigned(first), 19 - s); }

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

template <std::size_t N> inline void normalize(std::array<mpz_class, N> &row, Product &factor) {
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

struct Count {
    std::array<mpz_class, 4> row{1, 0, 0, 0};
    Product factor;
    void advance(int s, bool first, bool weighted, int other = -1) {
        std::array<mpz_class, 4> next{};
        for (int u : {s, other}) {
            if (u < 0)
                continue;
            for (auto [i, j, r] : table[u]) {
                if (first && !r)
                    continue;
                next[j] += row[i] * (weighted ? splits(r, first) : 1);
            }
        }
        row.swap(next);
    }
    void reduce() { normalize(row, factor); }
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
} // namespace decimal_ancestry
