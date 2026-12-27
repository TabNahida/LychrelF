#pragma once

// Read a middle word from both ends after one round of three additions.
// Branch i records an opposite pair of sum i. The five end flags are
// for the empty middle and for the four possible single middle digits.
#include <algorithm>
#include <array>
#include <compare>
#include <cstdint>
#include <deque>
#include <stdexcept>
#include <unordered_map>

namespace lychrel::quaternary::prefix {
using namespace std;
using Key = uint64_t;
using I = uint32_t;
struct Move {
    unsigned char t, q;
};
struct Arcs {
    array<Move, 8> rows{};
    int size = 0;
    void push_back(Move v) { rows.at(size++) = v; }
    const Move *begin() const { return rows.data(); }
    const Move *end() const { return rows.data() + size; }
};
struct Rules {
    Arcs next[7];
    int end[5];
};
inline Rules g[256];
// Low two bits hold the preceding digit. Three (high,low) bit pairs follow.
constexpr int G = 3 | (1 << 2) | (1 << 4) | (2 << 6);
inline void prepare(int p, int s, int t, int q, Arcs &r) {
    int i = (p >> (2 + 2 * t)) & 1, f = (p >> (3 + 2 * t)) & 1;
    int l = (s + f) & 3, o = (s + f) >> 2;
    for (int a : {0, 1}) {
        int h = s + a - 4 * i;
        if (h < 0 || h > 3)
            continue;
        int y = q | ((a + 2 * o) << (2 * t + 2));
        if (t == 2)
            r.push_back({uint8_t((p & 3) + l), uint8_t(y + h)});
        else
            prepare(p, h + l, t + 1, y, r);
    }
}
inline int terminal(int p, int c) {
    for (int t = 0; t < 3; t++) {
        int a = (p >> (2 + 2 * t)) & 1, f = (p >> (3 + 2 * t)) & 1;
        if (c < 0) {
            if (a != f)
                return -1;
        } else {
            c = c * 2 + f;
            if (c / 4 != a)
                return -1;
            c %= 4;
        }
    }
    return (p & 3) + max(0, c);
}
inline void init() {
    for (int p = 0; p < 256; p++) {
        for (int s = 0; s < 7; s++)
            prepare(p, s, 0, 0, g[p].next[s]);
        for (int d = 0; d <= 4; d++)
            g[p].end[d] = terminal(p, d - 1);
    }
}
struct Tree {
    array<I, 7> ch = {};
    I ends = 0;
    auto operator<=>(const Tree &) const = default;
};
struct Hash {
    size_t operator()(const Tree &a) const {
        Key v = a.ends;
        for (auto x : a.ch)
            v = v * 0x9e3779b97f4a7c15ull + x;
        return v ^ (v >> 30);
    }
    size_t operator()(Key x) const {
        x ^= x >> 28;
        x *= 0x9e3779b97f4a7c15ull;
        x ^= x >> 32;
        return x;
    }
};
struct Pair {
    I a, b;
};

template <int N> struct Projections {
    // Index zero accepts no words. Index one accepts every word.
    static constexpr I all = 1;
    I nil = 0;
    deque<Tree> trees;
    unordered_map<Tree, I, Hash> ids;
    unordered_map<Key, I, Hash> join;
    unordered_map<Key, Pair, Hash> mem[N];
    Key visited = 0;
    I node(Tree s) {
        if (trees.size() >= (1u << 28))
            throw length_error("node cap");
        auto [it, f] = ids.emplace(s, I(trees.size()));
        if (f)
            trees.push_back(s);
        return it->second;
    }

    Projections() {
        node({});
        Tree full;
        full.ends = 31;
        full.ch.fill(all);
        node(full);
        nil = node({{}, 1});
    }
    I comb(I a, I b) {
        if (a == all || b == all)
            return all;
        if (!a || a == b)
            return b;
        if (!b)
            return a;
        if (a > b)
            swap(a, b);
        Key k = Key(a) << 32 | b;
        auto it = join.find(k);
        if (it != join.end())
            return it->second;
        const auto &x = trees[a], &y = trees[b];
        Tree z;
        z.ends = x.ends | y.ends;
        for (int i = 0; i < 7; i++)
            z.ch[i] = comb(x.ch[i], y.ch[i]);
        I r = node(z);
        join.emplace(k, r);
        return r;
    }
    // Return overapproximations of each endpoint of a legal step
    // from the first language to the second, checking k disjoint pairs.
    Pair transfer(int k, int p, I a, I b) {
        if (!a || !b)
            return {};
        if (!k)
            return {a, b};
        Key id = Key(p) << 56 | Key(a) << 28 | b;
        auto it = mem[k].find(id);
        if (it != mem[k].end())
            return it->second;
        Tree l, r;
        auto &x = trees[a], &y = trees[b];
        auto &rule = g[p];
        if (x.ends) {
            if (x.ends & 1) {
                int d = rule.end[0];
                if (d >= 0 && (y.ends >> (1 + d) & 1)) {
                    l.ends |= 1;
                    r.ends |= 1 << (1 + d);
                }
            }
            for (int d = 1; d <= 4; d++)
                if (x.ends >> d & 1) {
                    int e = rule.end[d];
                    if (e >= 0 && (trees[y.ch[e]].ends & 1)) {
                        l.ends |= 1 << d;
                        r.ch[e] = nil;
                    }
                }
        }
        // At an unspecified width, a node can allow both centers and pairs.
        {
            for (int i = 0; i < 7; i++)
                if (x.ch[i]) {
                    for (auto e : rule.next[i])
                        if (y.ch[e.t]) {
                            auto z = transfer(k - 1, e.q, x.ch[i], y.ch[e.t]);
                            l.ch[i] = comb(l.ch[i], z.a);
                            r.ch[e.t] = comb(r.ch[e.t], z.b);
                        }
                }
        }
        Pair z{node(l), node(r)};
        mem[k].emplace(id, z);
        visited++;
        return z;
    }
    void clear() {
        for (auto &q : mem)
            q.clear();
        join.clear();
        visited = 0;
    }
};
} // namespace lychrel::quaternary::prefix
