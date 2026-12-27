// Read bit columns of h simultaneous samples in a power-of-two base.
// Each sweep applies the same transducer to one coordinate of a word.
// The final permutation sends its low digit and its new cut to the preceding row.
#include <algorithm>
#include <array>
#include <cstdint>
#include <iostream>
#include <map>
#include <stdexcept>
#include <utility>
#include <string>
#include <tuple>
#include <unordered_map>
#include <vector>
#include <bit>
using namespace std;
namespace {
using I = uint32_t;
using U = uint64_t;
using Bits = array<int, 7>;
struct Move {
    I out, id;
    bool center;
};
// Control fields p,q are the two required final carries, l,h,t are
// running signed carries, m is the midpoint test (-1 means fractional)
// and k is the set of possible signs on the unread prefixes.
// See docs/slow-bits.md for the arithmetic identities.
struct Machine {
    vector<Bits> states;
    map<Bits, I> index;
    vector<array<vector<Move>, 64>> table;
    vector<char> final;
    I add(Bits x) {
        auto [it, first] = index.emplace(x, index.size());
        if (first)
            states.push_back(x);
        return it->second;
    }
    Machine() {
        states.push_back({});
        index[{}] = 0;
        for (I i = 0; i < states.size(); i++) {
            auto [p, q, l, h, t, m, k] = states[i];
            final.push_back(i != 0 && p == l && q == h && t == 0 && (k & 2));
            auto &row = table.emplace_back();
            for (I ch = 0; ch < (i ? 64u : 16u); ch++) {
                int A = ch & 1, F = (ch >> 1) & 1, a = (ch >> 2) & 1, f = (ch >> 3) & 1;
                if (!i) {
                    for (int c : {0, 1})
                        for (int d : {0, 1})
                            for (int e : {-1, 0, 1}) {
                                if (e - d > 0 || e - d < -1)
                                    continue;
                                row[ch].push_back({I(a + 2 * f + 4 * c + 8 * d),
                                                   add({e - d, A - d, -F, c - F, -e, 1 + e, 7}),
                                                   a == f && c == F && d == A});
                            }
                    continue;
                }
                int w = (ch >> 4) & 1, v = (ch >> 5) & 1;
                int z = l + F - f, u = h + F;
                int c = z & 1, y = u & 1;
                for (int e : {0, 1}) {
                    int b = t + A + e - a, d = b & 1;
                    int mask = 0;
                    for (int s : {-1, 0, 1}) {
                        if (!(k & (1 << (1 + (s ? s : c + f - 1)))))
                            continue;
                        if (a != d) {
                            if (m != 1 || s || c != a || f != d)
                                continue;
                        } else if (m == 0) {
                            if (s < 0 || (!s && (!c || !f)))
                                continue;
                        } else if (m == 2) {
                            if (s > 0 || (!s && (c || f)))
                                continue;
                        }
                        mask |= 1 << (1 + s);
                    }
                    if (!mask)
                        continue;
                    int g = m + a + d;
                    int next = m < 0 || g % 2 ? -1 : g / 2;
                    I out = y + 2 * e + 4 * w + 8 * v + 16 * c + 32 * d;
                    I id = add({p, q, z >> 1, u >> 1, b >> 1, next, mask});
                    row[ch].push_back({out, id, w == v && y == F && e == A && c == f && d == a});
                }
            }
        }
    }
};
struct Edge {
    U ch;
    I to;
};
// Layer zero reads the single four-bit header of each coordinate.
// Every other edge reads six bits per coordinate, low column first.
struct Net {
    vector<I> off{0}, ends;
    vector<Edge> edges;
    I size() const { return off.size() - 1; }
    void put(U ch, I v) {
        if (edges.size() >= 160000000)
            throw runtime_error("edge limit, no decision");
        edges.push_back({ch, v});
    }
    void finish() { off.push_back(edges.size()); }

    // Strong bisimulation on labelled outgoing edges, including acceptance.
    // If refinement is unfinished, retain the original automaton.
    void reduce() {
        if (size() < 2)
            return;
        vector<char> stop(size());
        for (I j : ends)
            stop[j] = 1;
        vector<I> cls(stop.begin(), stop.end()), newid(size()), prev(size()), head;
        I cap = 0;
        vector<Edge> sorted = edges;
        vector<I> count(size());
        bool again = true;
        for (I it = 0; it < 7 && again; it++) {
            head.assign(bit_ceil(size()), ~0u);
            sorted = edges;
            I next = 0;
            for (I i = 0; i < size(); i++) {
                auto b = sorted.begin() + off[i], e = sorted.begin() + off[i + 1];
                for (auto j = b; j != e; j++)
                    j->to = cls[j->to];
                if (e - b > 1) {
                    sort(b, e, [](Edge x, Edge y) { return tie(x.ch, x.to) < tie(y.ch, y.to); });
                    e = unique(b, e, [](Edge x, Edge y) { return x.ch == y.ch && x.to == y.to; });
                }
                count[i] = e - b;
                U sig = cls[i] + 1;
                for (auto j = b; j != e; j++)
                    sig = (sig * 0xcad02c53203d444dULL ^ j->ch) + j->to;
                sig = (sig ^ (sig >> 31)) * 0xfbd8ce1e7dc10aadULL;
                I h = (sig ^ (sig >> 31)) & (head.size() - 1);
                I p = head[h];
                while (p != ~0u) {
                    if (cls[p] == cls[i] && count[p] == count[i] &&
                        equal(b, e, sorted.begin() + off[p],
                              [](Edge x, Edge y) { return x.ch == y.ch && x.to == y.to; }))
                        break;
                    p = prev[p];
                }
                if (p == ~0u) {
                    prev[i] = head[h];
                    head[h] = i;
                    newid[i] = next++;
                } else
                    newid[i] = newid[p];
            }
            again = cls != newid;
            cap = next;
            cls.swap(newid);
            if (cap == size())
                return;
        }
        if (again || cap == size())
            return;
        Net out;
        for (I j = 0; j < size(); j++)
            if (cls[j] == out.size()) {
                if (stop[j])
                    out.ends.push_back(out.size());
                for (I p = off[j]; p < off[j] + count[j]; p++)
                    out.put(sorted[p].ch, sorted[p].to);
                out.finish();
            }
        if (out.size() != cap || cls[0] != 0)
            throw runtime_error("bad quotient");
        *this = std::move(out);
    }
    void trim() {
        if (ends.empty()) {
            *this = Net{};
            return;
        }
        vector<I> pred(size() + 1), src(edges.size()), seen(size());
        for (auto e : edges)
            pred[e.to + 1]++;
        for (I j = 1; j < pred.size(); j++)
            pred[j] += pred[j - 1];
        auto ptr = pred;
        for (I j = 0; j < size(); j++)
            for (I p = off[j]; p < off[j + 1]; p++)
                src[ptr[edges[p].to]++] = j;
        vector<I> q = ends;
        for (auto i : ends)
            seen[i] = 1;
        for (I p = 0; p < q.size(); p++)
            for (I j = pred[q[p]]; j < pred[q[p] + 1]; j++)
                if (!seen[src[j]]) {
                    seen[src[j]] = 1;
                    q.push_back(src[j]);
                }
        I n = 0;
        for (auto &j : seen)
            if (j)
                j = ++n;
        if (!seen[0])
            throw logic_error("isolated end");
        Net z;
        for (I j = 0; j < size(); j++)
            if (seen[j]) {
                for (I p = off[j]; p < off[j + 1]; p++) {
                    auto [ch, t] = edges[p];
                    if (seen[t])
                        z.put(ch, seen[t] - 1);
                }
                z.finish();
            }
        for (I j : ends)
            z.ends.push_back(seen[j] - 1);
        *this = std::move(z);
    }
};
U spread(U x, int h) {
    U v = 0;
    for (int i = 0; i < h; i++)
        v |= x << (6 * i);
    return v;
}

// Mark exactly the synchronized bit controls that can reach an accepting
// suffix. Repeated sets of controls share their predecessor computations.
struct Suffix {
    using Set = std::array<U, 4>;
    struct Record {
        Set mask;
        array<I, 64> pred{};
    };
    vector<Record> data;
    map<Set, I> known;
    unordered_map<U, I> sums;
    const Machine &m;
    bool center;
    I accept;
    static bool has(const Set &s, I k) { return (s[k / 64] >> (k % 64)) & 1; }
    static void set(Set &s, I k) { s[k / 64] |= U(1) << (k % 64); }
    I intern(const Set &s) {
        auto [it, ok] = known.emplace(s, known.size());
        if (ok)
            data.push_back({s, {}});
        return it->second;
    }
    Suffix(const Machine &m, bool center) : m(m), center(center) {
        if (m.table.size() > 256)
            throw logic_error("control set overflow");
        intern({});
        Set s{};
        for (I i = 0; i < m.final.size(); i++)
            if (m.final[i])
                set(s, i);
        accept = intern(s);
    }
    I before(I v, I ch) {
        if (!center)
            ch &= 15;
        if (!data[v].pred[ch]) {
            Set s{};
            const Set &q = data[v].mask;
            for (I k = 1; k < m.table.size(); k++) {
                for (auto t : m.table[k][ch])
                    if ((!center || t.center) && has(q, t.id)) {
                        set(s, k);
                        break;
                    }
            }
            I w = intern(s);
            data[v].pred[ch] = w + 1;
        }
        return data[v].pred[ch] - 1;
    }
    I join(I x, I y) {
        if (!x || x == y)
            return y;
        if (!y)
            return x;
        auto [it, ok] = sums.emplace((U(x) << 32) | y, 0);
        if (ok) {
            Set s{};
            for (I i = 0; i < 4; i++)
                s[i] = data[x].mask[i] | data[y].mask[i];
            it->second = intern(s);
        }
        return it->second;
    }
    vector<I> allowed(const Net &g, I lane) {
        vector<I> pos(g.size() + 1), reach(g.size());
        for (auto &e : g.edges)
            pos[e.to + 1]++;
        for (I i = 1; i < pos.size(); i++)
            pos[i] += pos[i - 1];
        struct Arc {
            I src, ch;
        };
        vector<Arc> arcs(g.edges.size());
        auto ptr = pos;
        for (I i = 1; i < g.size(); i++)
            for (I p = g.off[i]; p < g.off[i + 1]; p++) {
                auto [c, j] = g.edges[p];
                arcs[ptr[j]++] = {i, I((c >> (6 * lane)) & 63)};
            }
        vector<I> active = g.ends;
        vector<char> queued(g.size());
        for (I i : g.ends) {
            reach[i] = accept;
            queued[i] = 1;
        }
        for (I j = 0; j < active.size(); j++) {
            I v = active[j];
            queued[v] = 0;
            for (I p = pos[v]; p < ptr[v]; p++) {
                auto [u, c] = arcs[p];
                I s = join(reach[u], before(reach[v], c));
                if (s == reach[u])
                    continue;
                reach[u] = s;
                if (!queued[u]) {
                    queued[u] = 1;
                    active.push_back(u);
                }
            }
        }
        return reach;
    }
};

struct Pairs {
    struct Item {
        I s, k, prev;
    };
    vector<I> head;
    vector<Item> q;
    explicit Pairs(I n) : head(n, ~0u) {
        q.reserve(n);
        add(0, 0);
    }
    I add(I s, I c) {
        for (I j = head[s]; j != ~0u; j = q[j].prev)
            if (q[j].k == c)
                return j;
        q.push_back({s, c, head[s]});
        return head[s] = q.size() - 1;
    }
};
Net trans(const Machine &m, const Net &g, I k, bool center) {
    if (g.ends.empty())
        return {};
    vector<char> stop(g.size());
    for (I j : g.ends)
        stop[j] = 1;
    Net out;
    Suffix backward(m, center);
    vector<I> viable = backward.allowed(g, k);
    Pairs work(g.size());
    auto &q = work.q;
    U mask = U(63) << (6 * k);
    for (I i = 0; i < q.size(); i++) {
        auto [s, c, unused] = q[i];
        if (stop[s] && m.final[c])
            out.ends.push_back(i);
        for (I p = g.off[s]; p < g.off[s + 1]; p++) {
            auto [ch, t] = g.edges[p];
            I u = ch >> (6 * k) & 63;
            for (auto [b, d, good] : m.table[c][u]) {
                if (center && !good)
                    continue;
                if (!Suffix::has(backward.data[viable[t]].mask, d))
                    continue;
                out.put((ch & ~mask) | (U(b) << (6 * k)), work.add(t, d));
            }
        }
        out.finish();
    }
    if (out.ends.empty())
        return {};
    return out;
}
// Determinize and minimize the projection that forgets the output.
// A cut that cannot emit even one column pair cannot close at the center.
struct Domain {
    vector<array<I, 16>> row;
    vector<char> final;
    array<I, 4> head;
    Domain(const Machine &m) {
        vector<vector<I>> todo;
        map<vector<I>, I> ids;
        auto add = [&](vector<I> s) {
            sort(s.begin(), s.end());
            s.resize(unique(s.begin(), s.end()) - s.begin());
            auto [it, ok] = ids.emplace(s, todo.size());
            if (ok)
                todo.push_back(std::move(s));
            return it->second;
        };
        for (I a = 0; a < 4; a++) {
            vector<I> init;
            for (auto t : m.table[0][a])
                init.push_back(t.id);
            head[a] = add(init);
        }
        for (I i = 0; i < todo.size(); i++) {
            final.push_back(
                any_of(todo[i].begin(), todo[i].end(), [&](I c) { return m.final[c]; }));
            array<I, 16> next;
            for (I j = 0; j < 16; j++) {
                vector<I> s;
                for (I c : todo[i])
                    for (auto t : m.table[c][j])
                        s.push_back(t.id);
                next[j] = add(std::move(s));
            }
            row.push_back(next);
        }
        vector<I> cls(final.begin(), final.end());
        for (;;) {
            map<array<I, 17>, I> color;
            vector<I> after;
            for (I i = 0; i < row.size(); i++) {
                array<I, 17> desc{};
                desc[0] = cls[i];
                for (I k = 0; k < 16; k++)
                    desc[k + 1] = cls[row[i][k]];
                after.push_back(color.emplace(desc, color.size()).first->second);
            }
            if (after == cls)
                break;
            cls.swap(after);
        }
        I n = *max_element(cls.begin(), cls.end()) + 1;
        vector<array<I, 16>> next(n);
        vector<char> accept(n);
        for (I i = 0; i < row.size(); i++) {
            for (I j = 0; j < 16; j++)
                next[cls[i]][j] = cls[row[i][j]];
            accept[cls[i]] = final[i];
        }
        for (I &i : head)
            i = cls[i];
        row.swap(next);
        final.swap(accept);
    }
    Net filter(const Net &g, int i, int h) const {
        if (!g.size())
            return {};
        Net out;
        Pairs work(g.size());
        auto &q = work.q;
        vector<char> stop(g.size());
        for (I i : g.ends)
            stop[i] = 1;
        for (I v = 0; v < q.size(); v++) {
            auto [s, k, unused] = q[v];
            if (stop[s] && final[k])
                out.ends.push_back(v);
            for (I j = g.off[s]; j < g.off[s + 1]; j++) {
                auto [ch, t] = g.edges[j];
                I a = ch >> (6 * i);
                I b = ch >> (6 * ((i + 1) % h));
                I u = s ? row[k][(a & 13) | (b & 2)] : head[a & 3];
                out.put(ch, work.add(t, u));
            }
            out.finish();
        }
        out.trim();
        return out;
    }
};
// In a six-bit symbol, bits 1,4,5 record E,C,D. Take them from
// the next coordinate. In a header only the last two bits move.
void twist(Net &g, int h) {
    for (I i = 0; i < g.size(); i++) {
        U mask = spread(i ? 50 : 12, h);
        for (I p = g.off[i]; p < g.off[i + 1]; p++) {
            U &a = g.edges[p].ch;
            a = (a & ~mask) | (((a >> 6) | (a << (6 * h - 6))) & mask);
        }
    }
}
struct Diagonal {
    array<array<U, 64>, 3> filter{};
    vector<array<I, 3>> data;
    Diagonal() {
        int n;
        if (!(cin >> n) || n != 44)
            throw invalid_argument("expected 44 templates");
        data.resize(n);
        for (int i = 0; i < n; i++)
            for (int j = 0; j < 3; j++) {
                I &c = data[i][j];
                if (!(cin >> c) || c >= (j ? 64u : 16u))
                    throw invalid_argument("bad symbol");
                filter[j][c] |= U(1) << i;
            }
    }
    // Complementing all digits and carry bits preserves every edge.
    Net start(int h, bool symmetry) const {
        Net g;
        for (I j = 0; j < data.size(); j++)
            if (!symmetry || data[j][1] < 32)
                g.put(spread(data[j][0], h), 3 * j + 1);
        g.finish();
        for (auto row : data) {
            g.put(spread(row[1], h), g.size() + 1);
            g.finish();
            g.put(spread(row[2], h), g.size() + 1);
            g.finish();
            g.ends.push_back(g.size());
            g.put(spread(row[2], h), g.size());
            g.finish();
        }
        return g;
    }
    // Reject the 44 diagonal words. At the first exit only, keep a
    // lexicographically least representative up to cyclic time rotation.
    Net subtract(const Net &g, int h, bool symmetry) const {
        vector<char> stop(g.size());
        for (I i : g.ends)
            stop[i] = 1;
        using Item = tuple<I, int, U, I>;
        map<Item, I> index;
        vector<Item> q;
        Net out;
        auto add = [&](I v, int pos, U b, I mask) {
            Item a{v, pos, b, mask};
            auto [it, ok] = index.emplace(a, index.size());
            if (ok)
                q.push_back(a);
            return it->second;
        };
        add(0, 0, ~U(0), symmetry ? (1u << h) - 1 : 1);
        for (I i = 0; i < q.size(); i++) {
            auto [s, pos, set, mask] = q[i];
            if (stop[s] && !set)
                out.ends.push_back(i);
            for (I p = g.off[s]; p < g.off[s + 1]; p++) {
                auto [c, v] = g.edges[p];
                U a = c & 63;
                U b = c == spread(a, h) ? (set & filter[pos][a]) : 0;
                I alive = mask;
                for (int k = 1; k < h; k++)
                    if (mask & (1u << k)) {
                        U z = (c >> (6 * k)) | ((c & ((U(1) << (6 * k)) - 1)) << (6 * h - 6 * k));
                        if (z < c) {
                            alive = 0;
                            break;
                        }
                        if (z > c)
                            alive &= ~(1u << k);
                    }
                if (alive)
                    out.put(c, add(v, min(pos + 1, 2), b, alive));
            }
            out.finish();
        }
        out.trim();
        return out;
    }
};
void run(const Machine &m, const Diagonal &d, int h, bool symmetry) {
    Net g = d.start(h, symmetry);
    Domain domain(m);
    for (int i = 1; i <= 36; i++) {
        if (i > 1) {
            Net q = trans(m, g, 0, true);
            for (int j = 1; j < h && !q.ends.empty(); j++)
                q = trans(m, q, j, true);
            if (!q.ends.empty())
                throw runtime_error("extra center");
        }
        for (int j = 0; j < h; j++) {
            g = trans(m, g, j, false);
            if (j)
                g = domain.filter(g, j - 1, h);
            g.reduce();
        }
        g = domain.filter(g, h - 1, h);
        g.reduce();
        twist(g, h);
        if (i == 1)
            g = d.subtract(g, h, symmetry);
        cout << h << " " << i << " " << g.size() << " " << g.edges.size() << " " << g.ends.size()
             << endl;
        if (g.ends.empty())
            return;
    }
    throw runtime_error("depth limit");
}
} // namespace
int main() {
    try {
        int h, mode;
        if (!(cin >> h >> mode) || h < 2 || h > 7 || mode < 0 || mode > 1)
            throw invalid_argument("ring size");
        Machine m;
        Diagonal d;
        auto all = d.data;
        sort(all.begin(), all.end());
        if (adjacent_find(all.begin(), all.end()) != all.end())
            throw invalid_argument("repeated template");
        for (auto [a, b, c] : all)
            if (!binary_search(all.begin(), all.end(), array<I, 3>{15 - a, 63 - b, 63 - c}))
                throw invalid_argument("missing complement");
        string extra;
        if (cin >> extra)
            throw invalid_argument("unexpected input");
        run(m, d, h, mode != 0);
    } catch (const exception &e) {
        cerr << e.what() << endl;
        return 1;
    }
}
