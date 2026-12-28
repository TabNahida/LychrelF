#pragma once

// A temporal group begins at a low shift and contains one high shift.
// Each adjacently required pair sum can be solved backwards, independently
// of the alphabet size. See docs/paired-short.md.
#include <algorithm>
#include <array>
#include <bit>
#include <cstdint>
#include <deque>
#include <iostream>
#include <limits>
#include <map>
#include <set>
#include <stdexcept>
#include <string>
#include <unordered_map>
#include <vector>
namespace lychrel::joins {
using namespace std;
// The alternating eight-step seam has four wide gates. At
// b = 8192 its label needs 68 bits. Other engines keep 64-bit keys.
#ifdef LYCHRELF_WIDE_JOIN
using U = __uint128_t;
struct LabelHash {
    size_t operator()(U x) const {
        return uint64_t(x) ^ (uint64_t(x >> 64) * 0x9e3779b97f4a7c15ULL);
    }
};
#else
using U = uint64_t;
using LabelHash = std::hash<U>;
#endif
using Id = uint32_t;
constexpr int cap = 24;
struct Cut {
    int a, d;
};
struct Gate {
    enum Mode { O, H, L };
    Mode mode;
    int b;
    int width() const { return mode == O ? 2 : 1 + bit_width(unsigned(b)); }
    int code(int a, int d) const { return mode == L ? 2 * (d + b - 1) - a : 2 * (a + 1) + d; }
    Cut cut(int k) const {
        return mode == L ? Cut{-(k & 1), k / 2 + 1 - b} : Cut{k / 2 - 1, k & 1};
    }
    int neutral(int v) const {
        return code((mode == H ? b : 1) * v - 1, 1 - (mode == L ? b : 1) * (1 - v));
    }
};
struct Node {
    U x;
    int demand, final;
    unordered_map<int, vector<Id>> to;
};
struct Group {
    int b;
    int n;
    vector<Gate> gate;
    int pos[48];
    U mask[48];
    deque<Node> nodes;
    unordered_map<U, Id, LabelHash> ids;
    Group(int base, vector<Gate> gates) : b(base), n(gates.size()), gate(gates) {
        int w = 0;
        for (int i = 0; i < n; i++) {
            pos[i] = w;
            int k = gate[i].width();
            w += k;
            if (w > int(8 * sizeof(U)))
                throw length_error("packed label");
            mask[i] = (U(1) << k) - 1;
        }
    }
    Cut at(U x, int i) const { return gate[i].cut((x >> pos[i]) & mask[i]); }
    Node inspect(U x) const {
        // The low shift fixes the first sum. An empty/single digit gap
        // must propagate from here all the way to the next low shift.
        auto [a, d] = at(x, 0);
        int req = -b * a - d, dem = d == 1 || d == 1 - b ? b - 1 : req;
        int z = 0;
        if (req != dem || req % 2)
            z = -1;
        int size = 1;
        for (int j = 1; j < n && z >= 0; j++) {
            auto s = at(x, j);
            z = 2 * z + size * s.a + s.d;
            if (gate[j].mode == Gate::H)
                size = b;
            if (z >= size)
                z = -1;
        }
        return {x, dem, z >= 0 ? 2 * z : -1, {}};
    }
    Id find(U x) {
        auto [it, fresh] = ids.emplace(x, nodes.size());
        if (fresh)
            nodes.push_back(inspect(x));
        return it->second;
    }
    // For O the sum has coefficient two. At H the high digit
    // comes from the offset. At L only the low digit is still free.
    template <class F> void undo(F &emit, const Node &k, int i, int t, U y) const {
        auto [a, d] = at(k.x, i);
        const auto &col = gate[i];
        if (i == 0) {
            int q = k.demand;
            for (int f = 0; f <= 1; f++) {
                int high = q + b * a + f, low = t - high;
                if (high >= 0 && high < b && low >= 0 && low < b)
                    emit(y | U(col.code(-f, (q + d) / b - low)));
            }
            return;
        }
        for (int f = 0; f <= 1; f++)
            for (int C = 0; C <= 1; C++) {
                int q, A, high;
                if (col.mode == Gate::H) {
                    high = a + f;
                    q = t - d + b * C - high;
                    A = q - b * f;
                    if (A < -1 || A >= b)
                        continue;
                } else {
                    int twice = t - d + b * (C - a) - f;
                    if (twice % 2)
                        continue;
                    q = twice / 2;
                    A = -f;
                    high = q + b * a + f;
                }
                if (q < 0 || q > 2 * b - 2 || high < 0 || high >= b || t - high < 0 ||
                    t - high >= b)
                    continue;
                undo(emit, k, i - 1, q, y | (U(col.code(A, C)) << pos[i]));
            }
    }
    const vector<Id> &steps(Id id, int t) {
        Node &v = nodes[id];
        auto [it, add] = v.to.try_emplace(t);
        if (add) {
            auto save = [&](U y) { it->second.push_back(find(y)); };
            undo(save, v, n - 1, t, 0);
        }
        return it->second;
    }
    bool can(Id x, int t) { return nodes[x].final == t || !steps(x, t).empty(); }
};
// The two-overflow case has only one temporal group. Its graph
// fits a BFS on full labels with a predecessor for each discovery.
// Fixed and repeated labels still count as distinct edges if their
// emitted digits differ. Store only the first incoming path.
struct Single {
    vector<U> state;
    vector<Id> parent, table;
    static constexpr Id missing = ~Id(0);
    size_t slot(U x) const {
        U h = (x ^ (x >> 24)) * 0x9e3779b97f4a7c15ULL;
        size_t j = (h ^ (h >> 31)) & (table.size() - 1);
        while (table[j] != missing && state[table[j]] != x)
            j = (j + 1) & (table.size() - 1);
        return j;
    }
    void add(U x, Id pred) {
        if (state.size() * 3 >= table.size() * 2) {
            table.assign(max<size_t>(16, table.size() * 2), missing);
            for (Id i = 0; i < state.size(); i++)
                table[slot(state[i])] = i;
        }
        Id &v = table[slot(x)];
        if (v == missing) {
            v = state.size();
            state.push_back(x);
            parent.push_back(pred);
        }
    }
    int run(const Group &g, U root, Id limit) {
        state.clear();
        parent.clear();
        table.clear();
        add(root, missing);
        for (Id i = 0; i < state.size(); i++) {
            if (state.size() > limit)
                return -2;
            auto a = g.inspect(state[i]);
            if (a.demand == a.final)
                return int(i);
            auto save = [&](U y) { add(y, i); };
            g.undo(save, a, g.n - 1, a.demand, 0);
        }
        return -1;
    }
};
using Ring = array<Id, cap>;
struct Hash {
    size_t operator()(const Ring &k) const {
        U u = 0x8765432112345678ULL;
        for (auto n : k)
            u = (u ^ (n + 0x9e3779b9U)) * 0x9e3779b97f4a7c15ULL;
        return u ^ (u >> 32);
    }
};
struct Center {
    int b, p, n, shift;
    string bits;
    vector<int> start;
    vector<Group> cols;
    Ring initial{};
    vector<Ring> states;
    vector<Id> parent;
    unordered_map<Ring, Id, Hash> ids;
    long long links = 0;
    Center(int B, string w, string c, int odd) : b(B), p(w.size()), bits(w) {
        if (b < 3 || b > 100000000 || p > 48 || c.size() != w.size() ||
            w.find_first_not_of("01") != string::npos ||
            c.find_first_not_of("01") != string::npos || odd < 0 || odd > 1 ||
            count(w.begin(), w.end(), '1') % 2)
            throw invalid_argument("size");
        vector<Gate> modes;
        shift = -1;
        for (int i = 0; i < p; i++) {
            Gate::Mode mode = Gate::O;
            if (w[i] == '1') {
                mode = odd ? Gate::L : Gate::H;
                odd ^= 1;
            }
            if (shift < 0 && mode == Gate::L)
                shift = i;
            modes.push_back({mode, b});
        }
        if (shift < 0)
            throw invalid_argument("no shift");
        rotate(modes.begin(), modes.begin() + shift, modes.end());
        for (int i = 0; i < p; i++)
            if (modes[i].mode == Gate::L)
                start.push_back(i);
        n = start.size();
        if (n < 1 || n > cap)
            throw length_error("number of temporal groups");
        start.push_back(p);
        cols.reserve(n);
        for (int j = 0; j < n; j++) {
            cols.emplace_back(b,
                              vector<Gate>(modes.begin() + start[j], modes.begin() + start[j + 1]));
            auto &g = cols.back();
            U x = 0;
            for (int i = 0; i < g.n; i++)
                x |= U(g.gate[i].neutral(c[(shift + start[j] + i) % p] - '0')) << g.pos[i];
            initial[j] = g.find(x);
        }
    }
    int demand(int j, const Ring &v) {
        j %= n;
        return cols[j].nodes[v[j]].demand;
    }
    void add(const Ring &k, Id from) {
        if (ids.emplace(k, states.size()).second)
            states.push_back(k), parent.push_back(from);
    }
    // A necessary look-ahead only. A child must admit another pair
    // or a terminal gap at each temporal group. The full cap test above
    // expansion requires all groups to admit a gap simultaneously.
    template <typename F> bool visit(const Ring &k, F emit) {
        bool good = true;
        const vector<Id> *opt[cap];
        for (int j = 0; j < n; j++) {
            auto &col = cols[j];
            int t = demand(j + 1, k);
            good &= col.nodes[k[j]].final == t;
        }
        if (good)
            return true;
        for (int j = 0; j < n; j++) {
            opt[j] = &cols[j].steps(k[j], demand(j + 1, k));
            if (opt[j]->empty())
                return false;
        }
        Ring child{};
        auto rec = [&](auto &&self, int j) -> void {
            if (j == n) {
                if (cols[n - 1].can(child.at(n - 1), demand(0, child)))
                    emit(child);
                return;
            }
            for (Id k : *opt[j]) {
                child[j] = k;
                if (j == 0 || cols[j - 1].can(child[j - 1], demand(j, child)))
                    self(self, j + 1);
            }
        };
        rec(rec, 0);
        return false;
    }
    int solve(Id limit) {
        if (n == 1) {
            Single bfs;
            auto &g = cols[0];
            int last = bfs.run(g, g.nodes[initial[0]].x, limit);
            if (last < 0)
                return last;
            // Only the witness path needs the general ring representation.
            vector<U> trace;
            for (Id j = last; j != Single::missing; j = bfs.parent[j])
                trace.push_back(bfs.state[j]);
            for (auto i = trace.rbegin(); i != trace.rend(); i++) {
                Ring node{};
                node[0] = g.find(*i);
                parent.push_back(Id(states.size()) - 1);
                states.push_back(node);
            }
            return int(states.size() - 1);
        }
        add(initial, ~Id(0));
        for (Id i = 0; i < states.size(); i++) {
            if (states.size() > limit)
                return -2;
            Ring u = states[i];
            if (visit(u, [&](const Ring &v) {
                    if (states.size() <= limit) {
                        ++links;
                        add(v, i);
                    }
                }))
                return i;
        }
        return -1;
    }
    vector<Id> path(int id) const {
        vector<Id> z;
        for (Id i = id; i != ~Id(0); i = parent[i])
            z.push_back(i);
        reverse(z.begin(), z.end());
        return z;
    }
    vector<Cut> emit(Id id) const {
        vector<Cut> row(p);
        for (int j = 0; j < n; j++)
            for (int l = 0; l < cols[j].n; l++) {
                auto &g = cols[j];
                row[(shift + start[j] + l) % p] = g.at(g.nodes[states[id][j]].x, l);
            }
        return row;
    }
};
} // namespace lychrel::joins
