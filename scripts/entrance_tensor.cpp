// Exact controls for the natural and paired cuts of the A_1 entrance tensor.
// Small bases use a literal bipartite adjacency list. Large dyadic cases
// use the proven spectral recursion with outward-rounded integer endpoints.
#include <bit>
#include <cstdint>
#include <gmpxx.h>
#include <iostream>
#include <map>
#include <stdexcept>
#include <vector>

namespace {
using U = unsigned long;
static_assert(sizeof(U) >= 8);

void require(bool ok, const char* reason) {
    if (!ok) throw std::logic_error(reason);
}

struct Forest {
    std::vector<std::vector<int>> adj;
    std::vector<int> degree;
    std::vector<bool> seen;
    std::map<int, U> counts;
    U edges = 0, second = 0;

    explicit Forest(int n): adj(n), degree(n), seen(n) {}

    void add(int u, int v) {
        adj[u].push_back(v);
        adj[v].push_back(u);
        ++degree[u];
        ++degree[v];
        ++edges;
    }

    // A depth-zero component is an edge. Each subsequent step attaches
    // one private leaf to every old vertex. Recognize this from degrees.
    int peel(std::vector<int>& nodes) {
        int depth = 0;
        while (nodes.size() > 2) {
            std::vector<int> core;
            for (int v : nodes) {
                if (degree[v] == 1) continue;
                int leaves = 0;
                for (int u : adj[v]) leaves += degree[u] == 1;
                require(leaves == 1, "missing or repeated private leaf");
                core.push_back(v);
            }
            require(core.size()*2 == nodes.size(), "unbalanced leaf removal");
            for (int v : nodes) --degree[v];
            nodes.swap(core);
            ++depth;
        }
        require(nodes.size() == 2 && degree[nodes[0]] == 1 && degree[nodes[1]] == 1,
                "invalid final edge");
        return depth;
    }

    void check() {
        for (int d : degree) second += U(d)*d;
        // Each component is a tree, so no off-diagonal Gram entry exceeds one.
        second -= edges;
        for (int i=0; i<int(adj.size()); ++i) {
            if (seen[i]) continue;
            std::vector<int> nodes{i};
            seen[i] = true;
            for (size_t j=0; j<nodes.size(); ++j) {
                for (int u : adj[nodes[j]]) {
                    if (seen[u]) continue;
                    nodes.push_back(u);
                    seen[u] = true;
                }
            }
            ++counts[peel(nodes)];
        }
    }
};

void graph(int b) {
    int d = b*(b-1);
    Forest g(2*d);
    for (int t=b; t>=2;) {
        for (int u=1; u<t; ++u) for (int v=b-t; v<b; ++v) {
            int z = t-1-u, w = 2*b-1-t-v;
            // Actual prefix and suffix, without complementing the columns.
            g.add((u-1)*b+v, d+w*(b-1)+z);
        }
        if (t%2) break;
        t /= 2;
    }
    g.check();
    std::cout << "G " << b << ' ' << g.edges << ' ' << g.second;
    for (auto [j, count] : g.counts) std::cout << ' ' << j << ' ' << count;
    std::cout << '\n';
}

const mpz_class D = mpz_class(1) << 96;
const mpz_class DD = D*D;
struct Interval {
    mpz_class a, b;
};

mpz_class root(const mpz_class& x) {
    mpz_class r;
    mpz_sqrt(r.get_mpz_t(), x.get_mpz_t());
    return r;
}

struct LowerMass {
    mpz_class lo = 0, hi = 0;
    U multiplicity = 0;
    void visit(U h, const Interval& x) {
        if (h == 1) return;
        // The two child eigenvalues of the Gram matrix are reciprocals.
        // Bound the larger by integer square roots and invert the interval.
        Interval up{(x.a+2*D+root(x.a*(x.a+4*D)))/2,
                    (x.b+2*D+root(x.b*(x.b+4*D))+2)/2};
        Interval down{DD/up.b, (DD+up.a-1)/up.a};
        require(0 < down.a && down.b < D && D < up.a, "insufficient precision");
        U copies = h%2 ? h*(h-1) : h*h/2;
        multiplicity += copies;
        lo += copies*down.a;
        hi += copies*down.b;
        if (h%2 == 0) {
            visit(h/2, up);
            visit(h/2, down);
        }
    }
};

void spectral(U b) {
    U q = b >> std::countr_zero(b);
    U d = b*(b-1), h = b/2, r = h*(h-1);
    U weight = (4*b*b-6*b+3*q-q*q)/3;
    LowerMass s;
    s.visit(h, {D,D});
    require(s.multiplicity == r, "spectral mass index");
    // Keep every value above 1, then enough units to cover 3/4 of the mass.
    require(4*s.hi <= weight*D && weight <= 2*b*b, "threshold is outside the unit plateau");
    mpz_class common = (4*(d-r)-weight)*D;
    mpz_class lower = (common+4*s.lo+4*D-1)/(4*D);
    mpz_class upper = (common+4*s.hi+4*D-1)/(4*D);
    require(lower == upper, "inconclusive rank enclosure");
    std::cout << "S " << b << ' ' << weight << ' ' << lower << ' '
              << s.lo << ' ' << s.hi << '\n';
}
} // namespace

int main() {
    try {
        int b;
        while (std::cin >> b) {
            require(b >= 2 && b%2 == 0 && b <= (1<<21), "even bases 2 through 2^21 only");
            if (b <= 512) graph(b);
            spectral(b);
        }
        require(std::cin.eof(), "invalid input");
    } catch (const std::exception& e) {
        std::cerr << e.what() << '\n';
        return 1;
    }
}
