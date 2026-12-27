// Find the shortest second and third quaternary layer delays.
// A tree is a language of opposite sums at a fixed width. Projections
// allow all continuations below the cutoff. Every remaining sample is
// checked by direct arithmetic, then inverted one round at a time.
#include "quad_round.hpp"
#include "quad_sums.hpp"
#include <bit>
#include <iostream>
#include <map>
#include <string>

namespace {
using namespace std;
using namespace lychrel::quaternary::prefix;
using lychrel::quaternary::step;
using U = lychrel::quaternary::Wide;
constexpr int rounds = 23, max_middle = 44, N = rounds + max_middle + 1;

// This cutoff is proved for every width in QuadArrival.lean.
int bound(int k) {
    if (k == 0)
        return 0;
    return k / 3 * 14 + (k % 3 == 0 ? 0 : k % 3 == 1 ? 9 : 11);
}

struct Arena : Projections<N> {
    I any[N] = {};
    Arena() {
        any[0] = nil;
        any[1] = node({{}, 30});
        for (int i = 2; i < N; i++) {
            Tree n;
            n.ch.fill(any[i - 2]);
            any[i] = node(n);
        }
    }
    // Keep lo <= leading sums equal to 3 < hi. After removing them,
    // sums 0,1,2,4 have no transition. QuadTrap excludes 6435.
    I restrict(I a, int lo, int hi) {
        if (!a || hi <= 0)
            return 0;
        auto s = trees[a];
        if (lo > 0) {
            Tree z;
            z.ch[3] = restrict(s.ch[3], lo - 1, hi - 1);
            return node(z);
        }
        s.ch[3] = restrict(s.ch[3], 0, hi - 1);
        s.ch[0] = s.ch[1] = s.ch[2] = s.ch[4] = 0;
        if (s.ch[6]) {
            Tree t = trees[s.ch[6]];
            if (t.ch[4]) {
                Tree u = trees[t.ch[4]];
                if (u.ch[3]) {
                    Tree v = trees[u.ch[3]];
                    v.ch[5] = 0;
                    u.ch[3] = node(v);
                }
                t.ch[4] = node(u);
            }
            s.ch[6] = node(t);
        }
        return node(s);
    }
    unordered_map<I, U> cnt;
    U count(I a) {
        if (a == all)
            throw logic_error("unbounded width");
        if (!a)
            return 0;
        auto i = cnt.find(a);
        if (i != cnt.end())
            return i->second;
        U n = popcount(trees[a].ends);
        for (auto w : trees[a].ch)
            n += count(w);
        return cnt[a] = n;
    }
};
// Reduce the search to a set of possible signatures at time one. The
// cutoffs affect runtime, never the acceptance of an actual infinite run.
I initial(Arena &z, int m, int layers, int tau, bool audit) {
    array<I, rounds + 1> x{};
    for (int i = 0; i <= rounds; i++) {
        int lo = 0;
        while (bound(lo + 1) <= i)
            lo++;
        int hi = N;
        if (i < tau) {
            hi = 1;
            while (hi <= layers && i + bound(layers - hi) >= tau)
                hi++;
        }
        x[i] = z.restrict(z.any[m + i], lo, hi);
    }
    for (int k = 4; k <= 22; k++) {
        auto cap = [&](int i) { return min(k, (audit ? 14 : 16) + max(0, 11 - i)); };
        for (int i = 0; i < rounds; i++) {
            x[i + 1] = z.transfer(cap(i), G, x[i], x[i + 1]).b;
            if (!x[i + 1])
                return 0;
        }
        for (int i = rounds - 1; i >= 0; i--) {
            x[i] = z.transfer(cap(i), G, x[i], x[i + 1]).a;
            if (!x[i])
                return 0;
        }
        if (z.count(x[1]) < (audit ? 5500000 : 2200000))
            break;
        if (z.visited > 2000000)
            z.clear();
    }
    return x[1];
}

U place(int exponent) { return U(1) << (2 * exponent); }
string digits(U x, int m) {
    string s(m, '0');
    for (int i = m - 1; i >= 0; i--) {
        s[i] += x & 3;
        x >>= 2;
    }
    if (x)
        throw logic_error("middle does not fit");
    return s;
}
int at(U x, int i) { return int((x >> (2 * i)) & 3); }
int opposite(U x, int d, int i) { return at(x, i) + at(x, d - 1 - i); }
U split(U x, int m, int i, int s) {
    return x + min(3, s) * place(i) + max(s - 3, 0) * place(m - 1 - i);
}

struct Scan {
    int m, layers, tau;
    Key seen = 0, alive = 0;
    map<U, Key> hits;
    Scan(int m, int layers, int tau) : m(m), layers(layers), tau(tau) {}

    // Incoming signatures for an exact time-one signature. Emit one
    // minimum representative for each, with the number of digit splits.
    void back(U y, int i, int p, U x, Key weight) {
        if (i == m / 2) {
            auto put = [&](U n) {
                if (!hits.emplace(n, weight).second)
                    throw logic_error("duplicate class");
            };
            if (m % 2) {
                int s = opposite(y, m + 1, i);
                for (int d = 0; d < 4; d++)
                    if (g[p].end[d + 1] == s)
                        put(x + d * place(i));
            } else if (g[p].end[0] == at(y, i))
                put(x);
            return;
        }
        int t = opposite(y, m + 1, i);
        for (int s = 0; s <= 6; s++)
            for (auto e : g[p].next[s])
                if (e.t == t)
                    back(y, i + 1, e.q, split(x, m, i, s), weight * min(s + 1, 7 - s));
    }
    // Input orientations need not be remembered. Step two already
    // depends only on these opposite sums and the central digit.
    void trial(U origin) {
        ++seen;
        U x = origin;
        int d = m + 1;
        for (int i = 2; i < tau; i++) {
            x = step(x, d++);
            if (!x)
                return;
        }
        const U mask = place(layers) - 1;
        if (d >= 2 * layers && (x & mask) == 0 && (x >> (2 * (d - layers))) == mask)
            return;

        // Stripping 3...0 commutes with the partial map. Conclude only
        // on an impossible next step or an exact affine certificate.
        for (int i = tau - 1; i <= 120; i++) {
            while (d >= 2 && !(x & 3) && at(x, d - 1) == 3) {
                x = (x - 3 * place(d - 1)) >> 2;
                d -= 2;
            }
            if (!d)
                return;
            if (d > 61)
                throw length_error("unresolved width");
            U y = step(x, d);
            if (!y)
                return;
            if (step(y, d + 1) == 3 * place(d + 1) + 4 * x) {
                ++alive;
                back(origin, 0, G, 0, 1);
                return;
            }
            x = y;
            d++;
        }
        throw runtime_error("unresolved orbit");
    }
    void visit(const Arena &z, I a, int i, U u) {
        if (!a)
            return;
        const auto &r = z.trees[a];
        if (2 * i >= m) {
            if (m % 2) {
                if (r.ends != 1)
                    throw logic_error("empty center");
                trial(u);
            } else {
                for (int d = 0; d < 4; d++)
                    if ((r.ends >> (d + 1)) & 1)
                        trial(u + d * place(i));
            }
            return;
        }
        for (int s = 0; s < 7; s++)
            if (r.ch[s])
                visit(z, r.ch[s], i + 1, split(u, m + 1, i, s));
    }
    void run(bool audit) {
        Arena z;
        I list = initial(z, m, layers, tau, audit);
        visit(z, list, 0, 0);
        if (z.count(list) != seen)
            throw logic_error("incomplete traversal");
        cout << "D " << layers << " " << m + 4 << " " << seen << " " << alive << " " << hits.size()
             << "\n";
        for (auto [x, w] : hits)
            cout << "H " << layers << " " << m + 4 << " 10" << digits(x, m) << "00 " << w << "\n";
        cout.flush();
    }
};
} // namespace

int main(int argc, char **argv) try {
    bool audit = argc == 2 && string(argv[1]) == "audit";
    if (argc > 1 && !audit)
        throw invalid_argument("optional argument: audit");
    init();
    for (int k : {2, 3}) {
        int last = k == 2 ? 34 : max_middle;
        for (int m = 0; m <= last; m++)
            Scan(m, k, bound(k)).run(audit);
    }
    return 0;
} catch (const exception &e) {
    cerr << e.what() << "\n";
    return 1;
}
