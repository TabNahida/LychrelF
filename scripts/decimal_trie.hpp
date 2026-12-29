// Common high-carry alphabet for active decimal strips. A vertex retains
// the first sums and an interned set of inner vectors for each strip.
#pragma once
#include <algorithm>
#include <array>
#include <cstdint>
#include <deque>
#include <map>
#include <stdexcept>
#include <unordered_map>
#include <vector>
namespace decimal_trie {
using namespace std;
using L = uint64_t;
using U = uint32_t;
using B = uint8_t;
constexpr int block = 53;
inline void require(bool x, const char *msg) {
    if (!x)
        throw runtime_error(msg);
}
constexpr char W[] = "10101001010100101000100010101001001110000111000110000";
const int N = 19;
using Row = array<U, N>;
struct Arc {
    B y, a;
};
// A gate (a,c) is encoded as 2*(a+1)+c. Enumerate the possible high digits.
struct Cell {
    Arc opt[19][2];
    int len[19] = {};
    void init(int d, int g) {
        int a = g / 2 - 1, c = g % 2;
        for (int i = 0; i < 19; i++)
            for (int h = 0; h < 10; h++) {
                int j = i + 10 * a - d * h;
                if (-1 <= j && j < d) {
                    require(len[i] < 2, "cell capacity");
                    opt[i][len[i]++] = {B(h + (i + c) % 10), B(2 * (1 + j) + (i + c) / 10)};
                }
            }
    }
};
inline Cell table[2][22];
// Hash-consed sets of possible inner sums. The zero id denotes the empty
// set and the one id a present leaf. A digest only selects a bucket.
struct Trie {
    struct Node {
        Row r;
        U prev;
    };
    deque<Node> nodes;
    U limit;
    unordered_map<L, U> ids, memo, un;
    Trie(U cap) : limit(cap) {
        nodes.push_back({{}, 0});
        nodes.push_back({{}, 0});
    }
    U intern(const Row &r) {
        L h = 0;
        for (auto x : r)
            h = h * 1717985437 + x;
        if (!h && r == Row{})
            return 0;
        U &i = ids[h];
        for (U j = i; j; j = nodes[j].prev)
            if (r == nodes[j].r)
                return j;
        require(nodes.size() <= limit, "column set budget exceeded");
        nodes.push_back({r, i});
        return i = nodes.size() - 1;
    }
    U full(int n) {
        U x = 1;
        for (int j = 0; j < n; j++) {
            Row r;
            r.fill(x);
            x = intern(r);
        }
        return x;
    }
    U join(U x, U y) {
        if (x == y || !y)
            return x;
        if (!x)
            return y;
        if (x > y)
            swap(x, y);
        L h = L(x) << 32 | y;
        auto a = un.find(h);
        if (a != un.end())
            return a->second;
        Row r;
        auto &m = nodes[x].r, &n = nodes[y].r;
        for (int i = 0; i < N; i++)
            r[i] = join(m[i], n[i]);
        return un.emplace(h, intern(r)).first->second;
    }
    U image(U x, int g, int b) {
        if (x < 2)
            return x;
        L h = (L(x) << 6) + g * 32 + b;
        auto k = memo.find(h);
        if (k != memo.end())
            return k->second;
        Row r{};
        auto &m = nodes[x].r;
        auto &v = table[g][b];
        for (int q = 0; q < N; q++)
            if (m[q]) {
                for (int j = 0; j < v.len[q]; j++) {
                    auto [y, a] = v.opt[q][j];
                    r[y] = join(r[y], image(m[q], g, a));
                }
            }
        return memo.emplace(h, intern(r)).first->second;
    }
};

// Each entry is a pair code and two child indices. A missing edge has id -1.
using Edge = array<int, 3>;
using Graph = vector<vector<Edge>>;
inline int adv(int q, int g, int d) { return g ? (q + 10) % 20 : (2 * q + 1 + d) % 21; }
inline int cut(int q, int g, int d) { return 2 * (1 + (g ? q % 10 : -d)) + q / 10; }

// Delete dead ends. Vertices with the same head and the same two children
// have identical labelled suffix languages, by induction from the last layer.
inline Graph reduce(const Graph &f) {
    const int length = int(f.size()) - 1;
    Graph a(f.size());
    vector<int> tags;
    for (int t = length; t >= 0; --t) {
        map<Edge, int> ids;
        vector<int> y;
        for (Edge v : f[t]) {
            int z = -1;
            if (t < length)
                for (int d = 1; d <= 2; d++)
                    if (v[d] != -1)
                        v[d] = tags.at(v[d]);
            if (t == length || max(v[1], v[2]) >= 0) {
                z = ids.emplace(v, ids.size()).first->second;
                if (z == int(a[t].size()))
                    a[t].push_back(v);
            }
            y.push_back(z);
        }
        require(!a[t].empty(), "no surviving path");
        tags.swap(y);
    }
    return a;
}

struct State {
    U i, a, b;
    bool operator==(State const &) const = default;
};
struct Hash {
    L operator()(State t) const { return (L(t.a) * 854433843824357ull + t.b) * 795392093ull + t.i; }
};

inline void initialize() {
    static_assert(sizeof(W) == block + 1);
    for (int g = 0; g < 2; g++)
        for (int a = 0; a < (g ? 22 : 4); a++)
            table[g][a].init(g ? 10 : 1, a);
}
} // namespace decimal_trie
