// Exact ancestry of [1,0,b-1,b-2,b-1,0,0] by doubling coordinates.
// See docs/five-chains.md. All digit sums include both copies of the center.
// A line gives the decimal base and a mode. 0 prints totals, 1 includes
// classes and 2 takes an additional integer to test for membership.
#include <gmpxx.h>

#include <algorithm>
#include <array>
#include <iostream>
#include <map>
#include <sstream>
#include <stdexcept>
#include <string>
#include <vector>

using Z = mpz_class;
using Sums = std::array<Z, 3>;
using Key = std::pair<unsigned, Sums>;
using Digits = std::vector<Z>;  // units first

static bool odd(const Z& n) { return mpz_odd_p(n.get_mpz_t()) != 0; }

static void require(bool test, const char* reason) {
    if (!test) throw std::runtime_error(reason);
}

static Digits step(const Z& b, const Key& row) {
    const auto& [w, s] = row;
    Digits ds;
    Z c = 0;
    for (unsigned i = 0; i < w; ++i) {
        c += s[std::min(i, w-1-i)];
        ds.push_back(c % b);
        c /= b;
    }
    if (c != 0) ds.push_back(c);
    return ds;
}

static Key key(const Digits& ds) {
    unsigned w = ds.size();
    require(w >= 3 && w <= 6, "wrong intermediate width");
    Sums s{};
    for (unsigned i = 0; 2*i < w; ++i) s[i] = ds[i]+ds[w-1-i];
    return {w, s};
}

struct Row {
    size_t depth, hit = 0;
};

using Table = std::map<Key, Row>;

static void insert(Table& table, const Key& k, size_t depth) {
    auto [it, fresh] = table.emplace(k, Row{depth});
    require(fresh || it->second.depth == depth, "conflicting arrival times");
}

static Table outer_widths(const Z& b) {
    Table table;
    insert(table, {6, {b, b-1, b-2}}, 1);
    if (!odd(b)) return table;
    const Z d = b/2;
    auto add_ab = [&](const Z& x, size_t i) {
        if (x > 0) {
            insert(table, {6, {x, 2*d, 4*d-x}}, i+2);
            insert(table, {6, {x, 3*d+1, 2*d-1-x}}, i+2);
        }
    };
    add_ab(d, 0);
    if (odd(d)) {
        Z t = d+1;
        size_t k = 1;
        while (!odd(t)) {
            t /= 2;
            add_ab(t-1, k++);
        }
        const Z y = t/2;
        if (y > 0) {
            insert(table, {6, {y, d, 2*d-y}}, k+2);
        } else {
            // b+1 is a power of two.
            insert(table, {3, {2*d, 2*d, 0}}, k+4);
            insert(table, {3, {4*d, 4*d, 0}}, k+3);
            insert(table, {4, {d, 2*d, 0}}, k+3);
            insert(table, {4, {2*d, 4*d, 0}}, k+2);
            insert(table, {4, {3*d, 4*d, 0}}, k+3);
        }
    } else {
        Z x = d;
        size_t k = 1;
        while (!odd(x)) {
            x /= 2;
            insert(table, {6, {x, 2*x, 3*x}}, k+2);
            insert(table, {6, {x, 3*x, 5*x}}, k+2);
            ++k;
        }
        const Z y = x/2;
        if (y > 0) insert(table, {6, {y, b+2*y+1, 3*y+1}}, k+2);
    }
    return table;
}

// Only try the five linear growth cases. Verify their carries in the forward direction.
static Table growth_roots(const Z& b, const Table& outer) {
    Table roots;
    insert(roots, {5, {b-1, b-1, 2*b-2}}, 2);
    for (const auto& [k, row] : outer) {
        if (k.first != 6 || row.depth == 1) continue;
        const auto& [X, Y, Zout] = k.second;
        const Z x = X+b-1, lo = Y-X, hi = lo+b-1;
        auto candidate = [&](const Z& y, const Z& twice_z) {
            if (y < 0 || y > 2*b-2 || twice_z < 0 || twice_z > 2*b-2 || odd(twice_z)) return;
            Key q{5, {x, y, twice_z}};
            if (key(step(b, q)) == k) insert(roots, q, row.depth+1);
        };
        candidate(lo, Zout-lo);
        candidate(lo, Zout-lo-1+b);
        candidate(b-1, Zout-b);
        candidate(hi, Zout-hi-1+b);
        candidate(hi, Zout-hi-2+2*b);
    }
    return roots;
}

static void add_chains(const Z& b, Table& table) {
    const Z radix = 2*b*b-1;
    for (const auto& [k, row] : growth_roots(b, table)) {
        const auto& [X, Y, twice_Z] = k.second;
        Z r = radix*X+b*Y+twice_Z/2;
        size_t t = row.depth;
        for (;;) {
            const Z x = r/radix, low = r%radix, y = low/b, z = low%b;
            if (x < 1 || x > 2*b-2 || y > 2*b-2) break;
            require(table.emplace(Key{5, {x, y, 2*z}}, Row{t++}).second, "intersecting chains");
            if (odd(r)) break;
            r /= 2;
        }
    }
}

static void first_hits(const Z& b, Table& table) {
    const Digits target{0, 0, b-1, b-2, b-1, 0, 1};
    std::vector<Table::iterator> order;
    for (auto it = table.begin(); it != table.end(); ++it) order.push_back(it);
    std::sort(order.begin(), order.end(), [](auto a, auto c) {
        return a->second.depth < c->second.depth;
    });
    for (auto it : order) {
        const Digits ds = step(b, it->first);
        auto& row = it->second;
        if (row.depth == 1) {
            require(ds == target, "missing target");
        } else {
            const auto& next = table.at(key(ds));
            require(next.depth+1 == row.depth, "broken chain");
            if (std::equal(ds.begin(), ds.end(), ds.rbegin())) row.hit = 1;
            else if (next.hit) row.hit = next.hit+1;
        }
    }
}

struct Stats {
    size_t rows = 0;
    Z count = 0, least = 0, positive = 0, strict = 0;

    void add(const Z& n, const Z& mass, bool clear, bool initial_palindrome) {
        ++rows;
        count += mass;
        if (least == 0 || least > n) least = n;
        if (clear) {
            positive += mass;
            strict += mass-int(initial_palindrome);
        }
    }
    void print() const {
        std::cout << ' ' << rows << ' ' << count << ' ' << least << ' '
                  << positive << ' ' << strict << '\n';
    }
};

static void calculate(const Z& b, int full) {
    Table table = outer_widths(b);
    add_chains(b, table);
    first_hits(b, table);
    std::array<Stats, 7> by_width{};
    Stats all;
    Z goal;
    for (const auto& d : Digits{1, 0, b-1, b-2, b-1, 0, 0}) goal = goal*b+d;
    all.add(goal, 1, true, false);
    std::cout << "B " << b << ' ' << full << '\n';
    for (const auto& [k, row] : table) {
        const auto& [w, s] = k;
        Digits ds(w);
        Z mass = 1, n = 0;
        bool pal = true;
        for (unsigned i = 0; 2*i < w; ++i) {
            const Z& a = s[i];
            if (odd(a)) pal = false;
            if (2*i+1 == w) {
                require(!odd(a), "odd center sum");
                ds[i] = a/2;
            } else {
                ds[i] = std::max(Z(i == 0 ? 1 : 0), Z(a-b+1));
                ds[w-1-i] = a-ds[i];
                mass *= std::min(a, Z(b-1))-ds[i]+1;
            }
        }
        for (const auto& d : ds) {
            require(d >= 0 && d < b, "digit out of range");
            n = n*b+d;
        }
        by_width[w].add(n, mass, !row.hit, pal);
        all.add(n, mass, !row.hit, pal);
        if (full) {
            std::cout << "H " << w << ' ' << row.depth;
            for (const Z& a : s) std::cout << ' ' << a;
            std::cout << ' ' << row.hit << ' ' << mass << ' ' << n << '\n';
        }
    }
    for (int w = 3; w <= 6; ++w) {
        std::cout << "W " << w;
        by_width[w].print();
    }
    std::cout << 'E';
    all.print();
}

// A point query uses a bounded number of multiple-precision operations.
// Recognize n = m*2^i. Zero is not an admissible m.
static bool scaled(const Z& n, const Z& m, size_t& i) {
    if (m <= 0 || n < m) return false;
    i = mpz_sizeinbase(n.get_mpz_t(), 2) - mpz_sizeinbase(m.get_mpz_t(), 2);
    return n == m << i;
}

static bool five_lookup(const Z& b, const Sums& s, size_t& depth) {
    const Z radix = 2*b*b-1;
    const Z lower = (b-1)*radix;
    Z r = radix*s[0]+b*s[1]+s[2]/2;
    size_t i = 0;
    if (r < lower) {
        i = mpz_sizeinbase(lower.get_mpz_t(), 2)-mpz_sizeinbase(r.get_mpz_t(), 2);
        r <<= i;
        if (r < lower) {
            r *= 2;
            ++i;
        }
    }
    if (r >= 2*lower) return false;
    const Z x = r/radix, low = r%radix, y = low/b, z = low%b;
    if (x == b-1) {
        depth = i+2;
        return y == b-1 && z == b-1;
    }
    if (!odd(b)) return false;
    const Z d = b/2, X = x-(b-1);
    size_t k;
    if (scaled(d+1, X+1, k)
            && ((y+X == 2*d && (z == d || z == 2*d)) || (y+X == 4*d && z == 2*d))) {
        depth = i+k+3;
        return true;
    }
    if (!scaled(d, X, k) || !k) return false;
    depth = i+k+3;
    return ((y == X || y == 2*d+X) && (z == X || z == d+X))
        || ((y == 2*X || y == 2*d+2*X) && (2*z == 3*X || 2*z == 2*d+3*X));
}

static bool lookup(const Z& b, Z n, size_t& depth) {
    Digits ds;
    while (n > 0 && ds.size() < 7) {
        ds.push_back(n%b);
        n /= b;
    }
    if (n || ds.size() < 3) return false;
    if (ds.size() == 7) {
        depth = 0;
        return ds == Digits{0, 0, b-1, b-2, b-1, 0, 1};
    }
    auto [w, s] = key(ds);
    if (w == 5) return five_lookup(b, s, depth);
    const auto& [x, y, z] = s;
    if (w == 6 && x == b && y == b-1 && z == b-2) {
        depth = 1;
        return true;
    }
    if (!odd(b)) return false;
    Z d = b/2;
    size_t k;
    if (w <= 4) {
        if (!scaled(b+1, 1, k)) return false;
        if (w == 3) {
            depth = k+(x == 2*d ? 4 : 3);
            return (x == 2*d || x == 4*d) && y == x;
        }
        depth = k+(x == 2*d ? 2 : 3);
        return (x == d && y == 2*d) || ((x == 2*d || x == 3*d) && y == 4*d);
    }
    if (scaled(d+1, x+1, k) && ((y == 2*d && z+x == 4*d) || (y == 3*d+1 && z+x+1 == 2*d))) {
        depth = k+2;
        return true;
    }
    if (scaled(d, x, k) && k && ((y == 2*x && z == 3*x) || (y == 3*x && z == 5*x))) {
        depth = k+2;
        return true;
    }
    if ((scaled(d+1, 2*x+1, k) && k && y == d && z+x == 2*d)
            || (scaled(d, 2*x+1, k) && k && y == 2*d+2*x+2 && z == 3*x+1)) {
        depth = k+3;
        return true;
    }
    return false;
}

int main() {
    try {
        std::string line;
        while (std::getline(std::cin, line)) {
            std::istringstream in(line);
            Z base;
            int mode;
            std::string extra;
            require((in >> base >> mode) && base >= 2 && mode >= 0 && mode <= 2,
                    "expected base >= 2 and mode 0, 1 or 2");
            if (mode == 2) {
                Z n;
                require((in >> n) && n >= 0 && !(in >> extra), "expected a nonnegative integer");
                size_t depth;
                const bool found = lookup(base, n, depth);
                std::cout << "Q " << base << ' ' << n << ' '
                          << (found ? std::to_string(depth) : "-1") << '\n';
            } else {
                require(!(in >> extra), "unexpected argument");
                calculate(base, mode);
            }
        }
    } catch (const std::exception& e) {
        std::cerr << e.what() << '\n';
        return 1;
    }
}
