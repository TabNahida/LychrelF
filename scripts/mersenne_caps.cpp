// All exponents L >= 5 at once.  Each letter contains one binary digit of
// every sum except the first.  Read low bits first.  The (L+1)st bits
// are terminal labels.  See docs/mersenne-caps.md for the equations.
#include <algorithm>
#include <array>
#include <compare>
#include <cstdint>
#include <iostream>
#include <map>
#include <stdexcept>
#include <unordered_map>
#include <utility>
#include <vector>

namespace {
using namespace std;
using Bits = uint32_t;
using U = uint64_t;
using V = vector<int>;
struct HashV {
    size_t operator()(const V &a) const {
        U h = a.size();
        for (auto v : a)
            h = h * 0x9e3779b97f4a7c15ULL + v;
        return h ^ (h >> 31);
    }
};
struct DFA {
    int mask;
    vector<V> go;
    vector<Bits> stop;
    int start = 1;
    explicit DFA(int d = 1) : mask((1 << (d - 1)) - 1) {
        go.assign(2, V(mask + 1, 1));
        go[0].assign(mask + 1, 0);
        stop = {0, 0xffffffffu};
    }
    int operator()(int node, int bits) const { return go[node][bits & mask]; }
    bool end(int node, int bits) const { return (stop[node] >> (bits & mask)) & 1; }
    void minimize() {
        int n = go.size(), cnt = 1;
        V id(n);
        for (;;) {
            map<pair<Bits, V>, int> classes;
            V neo;
            for (int i = 0; i < n; ++i) {
                V a;
                for (int v : go[i])
                    a.push_back(id[v]);
                int code = classes.emplace(make_pair(stop[i], a), classes.size()).first->second;
                neo.push_back(code);
            }
            int old = cnt;
            cnt = classes.size();
            id = move(neo);
            if (cnt == old)
                break;
        }
        vector<V> t(cnt);
        vector<Bits> f(cnt);
        for (int i = 0; i < n; i++)
            if (t[id[i]].empty()) {
                t[id[i]] = go[i];
                for (auto &v : t[id[i]])
                    v = id[v];
                f[id[i]] = stop[i];
            }
        go.swap(t);
        stop.swap(f);
        start = id[start];
    }
};
// Second sum in a run of at least two tight gaps following growth.
DFA beginQ(int s) {
    // all ones except the first bit and the small numbers
    DFA a(2);
    a.go.resize(17, V(2));
    a.stop.resize(17);
    a.stop[1] = 0;
    for (int k = 1; k < 8; k++)
        for (int i = 0; i < 2; i++)
            a.go[k][i] = 2 * k + i;
    for (int k = 8; k < 16; k++) {
        int x = ((k & 1) << 2) + (k & 2) + ((k >> 2) & 1);
        a.stop[k] = 0;
        if ((s == 1 && x <= 3) || (s == 2 && 1 <= x && x <= 7))
            a.go[k][0] = k, a.stop[k] = 1;
        if (s != 2 && x == 6)
            a.go[k][1] = 16;
    }
    a.go[16][1] = 16;
    a.stop[16] = 1;
    a.minimize();
    return a;
}
// Non-deterministic transducer. The ends carry x | (y << 4).
// h,f are the next high and low carry bits, z the high digit bit.
// mark counts the extra positions above the quiet carry words.
struct Arc {
    int next, x, y, h, f, z, mark;
    auto operator<=>(const Arc &) const = default;
};
struct Vertex {
    int i, j;
    vector<Arc> arcs;
    V ends;
    Vertex(int i = 0, int j = 0) : i(i), j(j) {}
};
struct Net {
    vector<Vertex> v;
    V init;
    int depth = 1;
    bool empty() const { return init.empty(); }
    void trim() {
        int n = v.size();
        vector<V> back(n);
        V good(n, -1), q;
        for (int i = 0; i < n; i++) {
            if (!v[i].ends.empty())
                good[i] = int(q.size()), q.push_back(i);
            for (auto a : v[i].arcs)
                back[a.next].push_back(i);
        }
        for (unsigned j = 0; j < q.size(); j++)
            for (int z : back[q[j]])
                if (good[z] < 0)
                    good[z] = int(q.size()), q.push_back(z);
        vector<Vertex> out;
        out.reserve(q.size());
        for (int i : q) {
            auto &p = v[i];
            out.emplace_back(p.i, p.j);
            auto &np = out.back();
            np.ends = move(p.ends);
            for (auto a : p.arcs)
                if (good[a.next] >= 0) {
                    a.next = good[a.next];
                    np.arcs.push_back(a);
                }
        }
        V roots;
        for (int u : init)
            if (good[u] >= 0)
                roots.push_back(good[u]);
        init = move(roots);
        v = move(out);
    }
    // Coalesce vertices with matching output labels and successor classes.
    void minimize() {
        int n = v.size();
        if (n == 0)
            return;
        V cl(n);
        for (;;) {
            map<V, int> names;
            V ids(n);
            for (int i = 0; i < n; i++) {
                auto &p = v[i];
                V code = {p.i, p.j, (int)p.ends.size()};
                code.insert(code.end(), p.ends.begin(), p.ends.end());
                // 4 bits per sum vector, 3 carry/digit bits, 2 tag bits.
                V ar;
                for (auto e : p.arcs)
                    ar.push_back((cl[e.next] << 13) | (e.x << 9) | (e.y << 5) | (e.h << 4) |
                                 (e.f << 3) | (e.z << 2) | e.mark);
                sort(ar.begin(), ar.end());
                ar.erase(unique(ar.begin(), ar.end()), ar.end());
                code.insert(code.end(), ar.begin(), ar.end());
                ids[i] = names.emplace(code, names.size()).first->second;
            }
            if (ids == cl)
                break;
            cl = move(ids);
        }
        vector<Vertex> out;
        for (int i = 0; i < n; i++) {
            if ((int)out.size() != cl[i])
                continue;
            auto &p = v[i];
            for (auto &e : p.arcs)
                e.next = cl[e.next];
            sort(p.arcs.begin(), p.arcs.end());
            p.arcs.erase(unique(p.arcs.begin(), p.arcs.end()), p.arcs.end());
            out.push_back(move(p));
        }
        for (auto &i : init)
            i = cl[i];
        sort(init.begin(), init.end());
        init.erase(unique(init.begin(), init.end()), init.end());
        v = move(out);
    }
};
int shiftAmount(int s, int y) {
    if (y == 1)
        return s == 3 ? 2 : 1;
    return s == 1 ? 0 : 1;
}
// For fixed outer sums, choose the incoming high carry on the
// growth step. Repeat the last quiet letter to cover every L >= 5.
Net outer(int s, int y) {
    Net n;
    int d = shiftAmount(s, y), cnt = 5 - d;
    for (int i = 0; i <= 1; i++) {
        int start = n.v.size();
        n.init.push_back(start);
        for (int k = 0; k <= cnt + d; k++)
            n.v.emplace_back(i, 1);
        for (int k = 0; k <= cnt; k++)
            n.v[start + k].arcs.push_back({start + min(k + 1, cnt), 0, 0, y == 1 || (y == 3 && !k),
                                           0, ((y - 1 + i) >> k) & 1, 0});
        for (int k = 0; k < d; k++)
            n.v[start + cnt + k].arcs.push_back({start + cnt + k + 1, 0, 0, 0, 0, 0, k + 1});
        n.v.back().ends.push_back(0);
    }
    return n;
}
// Take the union over the allowed next outer sums, forget the
// outgoing ports and the destination words, then determinize.
DFA project(int d, const vector<Net> &nets) {
    DFA a(d);
    a.go.resize(1);
    a.stop.resize(1);
    V offsets;
    vector<const Vertex *> nodes;
    V roots;
    for (const auto &net : nets) {
        for (int i : net.init)
            roots.push_back(i + int(nodes.size()));
        int start = nodes.size();
        for (auto &p : net.v) {
            offsets.push_back(start);
            nodes.push_back(&p);
        }
    }
    unordered_map<V, int, HashV> ids;
    vector<V> states(1);
    auto label = [&](V &s) -> int {
        if (s.empty())
            return 0;
        sort(s.begin(), s.end());
        s.erase(unique(s.begin(), s.end()), s.end());
        auto [it, add] = ids.emplace(s, states.size());
        if (add) {
            if (states.size() > 500000)
                throw runtime_error("determinization");
            states.push_back(s);
        }
        return it->second;
    };
    a.start = label(roots);
    for (int k = 1; k < int(states.size()); k++) {
        array<V, 16> next;
        Bits last = 0;
        for (int node : states[k]) {
            for (auto e : nodes[node]->arcs)
                next[e.x].push_back(offsets[node] + e.next);
            for (int j : nodes[node]->ends)
                last |= 1u << (j & 15);
        }
        V choices;
        for (int j = 0; j <= a.mask; j++)
            choices.push_back(label(next[j]));
        a.go.push_back(move(choices));
        a.stop.push_back(last);
    }
    a.minimize();
    return a;
}

// v is the old vertex, st and tg are the intersected language states.
// The growth carries I,J and the signed correction delta persist.
// X,Y,Z,R,S are the carries of the bit additions. mix records the
// bits seen in S. fix requires a constant remaining high part of Z.
// seen records zero bits and outstanding exclusions of constant tails.
struct Coord {
    int v, st, tg;
    int I, J, delta;
    int X, Y, Z, R, S, mix, fix, seen;
    bool operator==(const Coord &) const = default;
};
struct Hash {
    size_t operator()(const Coord &c) const {
        U h = 0;
        for (int x :
             {c.v, c.st, c.tg, c.I, c.J, c.delta, c.X, c.Y, c.Z, c.R, c.S, c.mix, c.fix, c.seen})
            h = h * 0x9e3779b97f4a7c15ULL + x;
        return h ^ (h >> 30);
    }
};
Net extend(const Net &prev, int d, const DFA &A, const DFA &B) {
    Net net;
    net.depth = prev.depth + 1;
    if (prev.init.empty() || !A.start || !B.start)
        return net;
    int C = 1 << d, bit = 1 << (prev.depth - 1);
    unordered_map<Coord, int, Hash> ids;
    vector<Coord> state;
    auto label = [&](const Coord &c) {
        auto [it, add] = ids.emplace(c, state.size());
        if (add) {
            if (state.size() >= 2000000)
                throw runtime_error("lane state budget");
            state.push_back(c);
            net.v.emplace_back(c.I, c.J);
        }
        return it->second;
    };
    for (int v : prev.init) {
        auto &p = prev.v[v];
        for (int i = 0; i < 2; i++)
            for (int j = 0; j < 2; j++)
                for (int delta = -3; delta < C; ++delta)
                    net.init.push_back(label({v, A.start, B.start, i, j, delta, C * p.i + delta, 0,
                                              p.i + i, p.j + j, p.i, 0, 0, 0}));
    }
    for (unsigned node = 0; node < state.size(); ++node) {
        auto c = state[node];
        auto &p = prev.v[c.v];
        // Close the high bits, including the correction when d=0.
        for (int l : p.ends) {
            if (c.X < 0 || c.X > 1 || c.Y < 0 || c.Y > 1)
                continue;
            if (c.Z + (d ? 0 : c.delta) || c.R + (d ? 0 : c.delta + p.i - c.J))
                continue;
            if (!(c.seen & 1) || !(c.seen & 2))
                continue;
            if (c.seen & 24)
                continue;
            int xx = (l & 15) + bit * c.X, yy = (l >> 4) + bit * c.Y;
            if (A.end(c.st, xx) && B.end(c.tg, yy))
                net.v[node].ends.push_back(xx + (yy << 4));
        }
        // Carry words have t=L-d bits. Inject the correction at bit t.
        for (auto a : p.arcs) {
            int span = a.mark ? 1 : 2;
            for (int F = 0; F < span; F++) {
                int sum = c.X + C * (a.h + F);
                int xx = a.x + bit * (sum & 1);
                int st = A(c.st, xx);
                if (!st)
                    continue;
                for (int H = 0; H < span; H++) {
                    if (a.h != F && (a.h != H || a.f != F))
                        continue;
                    int r = c.R + a.h + F + a.f + H + (a.mark == 1 ? c.delta + C * (p.i - c.J) : 0);
                    int y = c.Y + a.z + (r & 1);
                    int yy = a.y + bit * (y & 1), tg = B(c.tg, yy);
                    if (!tg)
                        continue;
                    int z = c.Z + a.h + F + a.f + H + (a.mark == 1 ? c.delta : 0);
                    if (c.fix && c.fix != 1 + (z & 1))
                        continue;
                    int seen = c.seen | ((z & 1) ? 0 : 1) | ((r & 1) ? 0 : 2);
                    seen &= (z & 1) ? ~8 : ~16;
                    int S = c.S + a.h + F;
                    int mix = c.mix | (1 << (S & 1)), fix = c.fix;
                    // Split outputs require a tie. Mixed inputs with equal
                    // outputs forbid the same tie. The current bit belongs to
                    // the low suffix, so restrictions begin on the next bit.
                    if (a.h != F) {
                        if (mix == 3 || (z >> 1) != 2 - (S & 1))
                            continue;
                        fix = 1 + (S & 1);
                    }
                    if (a.h == F && H != a.f && mix != 3 && (S >> 1) != (S & 1) &&
                        (z >> 1) == 2 - (S & 1))
                        seen |= (S & 1) ? 16 : 8;
                    Coord after{a.next, st,     tg,     c.I,    c.J, c.delta, sum >> 1,
                                y >> 1, z >> 1, r >> 1, S >> 1, mix, fix,     seen};
                    int target = label(after);
                    net.v[node].arcs.push_back({target, xx, yy, H, F, z & 1, a.mark});
                }
            }
        }
    }
    net.trim();
    if (net.v.size() > 400000)
        throw runtime_error("overpacked");
    net.minimize();
    return net;
}

} // namespace

int main() try {
    constexpr int depth = 5;
    // D[n][k][s] covers k pairs at the start of n tight gaps.
    // At the very last gap we only use the bound on the outer sum.
    DFA D[10][depth + 1][4];
    for (int n = 2; n <= 9; n++) {
        for (int s = 1; s <= 3; s++)
            D[n][2][s] = beginQ(s);
        if (n == 2)
            continue;
        for (int s = 1; s <= 3; s++) {
            vector<Net> net(4);
            for (int y = 1; y <= 3; y++) {
                if (s != 1 && ((s == 3) != (y == 1)))
                    continue;
                net[y] = extend(outer(s, y), shiftAmount(s, y), D[n][2][s], D[n - 1][2][y]);
            }
            for (int k = 3; k <= min(depth, n); k++) {
                for (int y = 1; y <= 3; y++) {
                    if (net[y].empty())
                        continue;
                    net[y] = extend(net[y], shiftAmount(s, y), DFA(1), D[n - 1][min(n - 1, k)][y]);
                }
                D[n][k][s] = project(k, net);
            }
        }
        for (int k = 3; k <= min(depth, n); k++)
            for (int s = 1; s <= 3; s++) {
                const auto &a = D[n][k][s];
                cout << n << ' ' << k << ' ' << s << ' ' << a.go.size() << ' ' << a.start << '\n';
                for (size_t i = 0; i < a.go.size(); i++) {
                    cout << a.stop[i];
                    for (int t : a.go[i])
                        cout << ' ' << t;
                    cout << '\n';
                }
            }
    }
    if (!cout)
        return 1;
    return 0;
} catch (const exception &e) {
    cerr << e.what() << '\n';
    return 1;
}
