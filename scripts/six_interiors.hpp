#pragma once

// Period six and three new digits. The axis is counted from the right
// modulo three. The overflow schedule here is O H O H O H throughout.
#include "return_cuts.hpp"
#include <map>
#include <set>

namespace lychrel::six {
using namespace lychrel::returns;

struct Triple {
    int sum, axis_digit, axis;
    auto operator<=>(const Triple &) const = default;
};
using Targets = std::map<Key, Triple>;

// Exactly one axis column and two adjacent off-axis columns. The latter
// produce the same carry even if both propagate. If all columns propagate,
// the output is constant and a nonconstant triple cannot return.
inline Key terminal(const Layout &l, Triple t) {
    const int b = l.b, n = l.n;
    auto [D, m, j] = t;
    Key key = 0;
    for (int i = 0; i < 6; ++i) {
        int q = D - m;
        if (m < 0 || m > n || q < 0 || q > 2 * n || q == 2 * m)
            return 0;
        int e = 2 * m >= b || (2 * m == n && q >= b);
        int f = q >= b || (q == n && 2 * m >= b);
        int c = j == 2 ? e : f;
        if (i % 2 == 0) {
            key |= l.plain(i, c, j == 0 ? e : f);
            m = 2 * m + f - b * e;
        } else {
            int z = j == 2 ? 2 * m - b * e : q - b * f;
            key |= l.slot(i / 2, z + c, 1 << c);
            m = q - n * f;
            j = (j + 2) % 3;
        }
        D = 2 * D - n * (e + 2 * f);
    }
    return t == Triple{D, m, j} ? key : 0;
}

// Independent validation of the terminal by ordinary column arithmetic.
inline Key column_check(const Layout &l, Triple t) {
    auto [D, m, j] = t;
    Key key = 0;
    for (int i = 0; i < 6; ++i) {
        int s[3], a[3], c[4] = {};
        if (3 * m == D)
            return 0;
        for (int u = 0; u < 3; ++u) {
            s[u] = j == u ? 2 * m : D - m;
            c[0] = (s[u] + c[0]) / l.b;
        }
        for (int u = 0; u < 3; ++u) {
            a[u] = (s[u] + c[u]) % l.b;
            c[u + 1] = (s[u] + c[u]) / l.b;
        }
        if (c[0] != c[3])
            throw std::logic_error("carry did not settle");
        if (i % 2 == 0)
            key |= l.plain(i, c[0], c[2 * j % 3 + 1]);
        else {
            int a0 = (2 * j + 1) % 3;
            key |= l.slot(i / 2, s[a0] - l.b * c[a0 + 1] + c[0], 1 << c[0]);
            j = (j + 2) % 3;
        }
        D = a[0] + a[1] + a[2];
        m = a[j];
    }
    return t == Triple{D, m, j} ? key : 0;
}

// D is a multiple of both n/gcd(n,63) and gcd(n,63). In a pair OH,
// r=3m-D goes to -2r+(2b+1)(e_O-f_O)+n(e_H-f_H). After three pairs
// the two signed sums have coefficients 4,-2,1. See docs/six-returns.md.
inline Targets triples(const Layout &l, bool brute = false) {
    if (l.p != 6 || l.g != 3 || l.end[0] != 1 || l.end[1] != 3 || l.end[2] != 5 || l.b < 3 ||
        l.b > 100001)
        throw std::invalid_argument("six-step layout");
    const int n = l.n, g = std::gcd(n, 63);
    Targets out;
    auto include = [&](int D, int m) {
        if (m < 0 || m > n || m > D || D - m > 2 * n || D == 3 * m)
            return;
        for (int j = 0; j < 3; ++j) {
            Triple t{D, m, j};
            Key k = brute ? column_check(l, t) : terminal(l, t);
            if (!k)
                break;
            if (k != column_check(l, t))
                throw std::logic_error("interior solvers disagree");
            auto [it, fresh] = out.emplace(k, t);
            if (!fresh && it->second != t)
                throw std::logic_error("ambiguous terminal");
        }
    };
    for (int D = n / g; D < 3 * n; D += n / g) {
        if (D % g)
            continue;
        if (brute) {
            for (int m = 0; m <= n; ++m)
                include(D, m);
        } else {
            for (int i = -7; i <= 7; ++i)
                for (int j = -7; j <= 7; ++j) {
                    int v = 9 * D + (2 * n + 3) * i + n * j;
                    if (v % 27 == 0)
                        include(D, v / 27);
                }
        }
    }
    return out;
}
} // namespace lychrel::six
