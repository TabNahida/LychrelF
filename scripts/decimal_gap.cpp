// Enumerate the decimal blocks which preserve a particular seven-step
// boundary and leave a maximal band. Produce positive integer vectors
// for independently bounding the two growth rates in decimal_gap.py.
#include <algorithm>
#include <array>
#include <cstdint>
#include <iostream>
#include <map>
#include <stdexcept>
#include <string>
#include <vector>

namespace {
using namespace std;
using Cut = array<uint8_t, 6>;
using Wide = __uint128_t;
constexpr Cut root{2, 2, 0, 21, 0, 11};

struct Edge {
    int dest;
    unsigned weight;
};
using Graph = vector<vector<Edge>>;

struct Search {
    map<Cut, int> ids;
    vector<Cut> keys;
    Graph adj, rev;
    int put(const Cut &v) {
        auto [it, fresh] = ids.emplace(v, int(keys.size()));
        if (fresh) {
            keys.push_back(v);
            adj.emplace_back();
            rev.emplace_back();
        }
        return it->second;
    }

    // At layer seven both emitted digits must be nine. The boundary
    // carries at the left end of that row are zero, hence the input
    // sum there must be nine and both carries at the right are zero too.
    void walk(int i, Cut &v, unsigned k, int q, unsigned weight) {
        if (k == 6) {
            if (q != 9)
                return;
            int dest = put(v);
            adj[i].push_back({dest, weight});
            rev[dest].push_back({i, weight});
            return;
        }
        int z = keys[i][k];
        int c = z % 2, back = z / 2 % 2;
        bool growth = (k == 3 || k == 5);
        for (int b = 0; b < 2; ++b) {
            if ((q + b) / 10 != back)
                continue;
            int high = growth ? z / 4 - 1 : (q + b) % 10;
            int low = (q + c) % 10;
            v[k] = uint8_t((growth ? 4 + 4 * ((q + b) % 10) : 0) + 2 * b + (q + c) / 10);
            walk(i, v, k + 1, low + high, weight);
        }
    }
    Graph component(vector<Cut> &out) {
        put(root);
        for (int i = 0; i < int(keys.size()); ++i)
            for (int q = 0; q <= 18; ++q) {
                Cut v{};
                walk(i, v, 0, q, 1 + min(q, 18 - q));
            }
        vector<int> todo{0}, id(keys.size(), -1);
        id[0] = 0;
        for (size_t i = 0; i < todo.size(); ++i)
            for (auto e : rev[todo[i]])
                if (id[e.dest] < 0) {
                    id[e.dest] = int(todo.size());
                    todo.push_back(e.dest);
                }
        Graph edges(todo.size());
        for (size_t i = 0; i < todo.size(); ++i) {
            out.push_back(keys[todo[i]]);
            unsigned w = 0;
            for (auto e : adj[todo[i]])
                if (id[e.dest] >= 0) {
                    edges[i].push_back({id[e.dest], e.weight});
                    w += e.weight;
                }
            if (w == 0 || w >= 256)
                throw runtime_error("unexpected row sum");
        }
        return edges;
    }
};

// Fixed precision suffices to suggest a vector. The bound only uses
// exact inequalities verified on the emitted integers, never convergence.
vector<Wide> candidate(const Graph &g, bool weighted) {
    const Wide top = Wide(1) << 120;
    vector<Wide> a(g.size(), top), b(g.size());
    for (int k = 0; k < 4200; ++k) {
        Wide m = 0;
        for (size_t i = 0; i < g.size(); ++i) {
            Wide x = 0;
            for (auto e : g[i])
                x += a[e.dest] * (weighted ? e.weight : 1);
            m = max(m, x);
            b[i] = x;
        }
        // All inputs are <=2^120 and row sums are <256.
        int shift = 0;
        while (m > top) {
            ++shift;
            m >>= 1;
        }
        for (auto &x : b)
            x >>= shift;
        a.swap(b);
    }
    return a;
}
string show(Wide x) {
    if (!x)
        throw runtime_error("zero vector entry");
    string s;
    do {
        s += char('0' + x % 10);
        x /= 10;
    } while (x);
    reverse(s.begin(), s.end());
    return s;
}
} // namespace
int main(int argc, char **) try {
    if (argc != 1)
        throw invalid_argument("usage: decimal_gap");
    vector<Cut> keys;
    Graph g = Search().component(keys);
    auto a = candidate(g, false), b = candidate(g, true);
    map<Cut, size_t> order;
    for (size_t i = 0; i < keys.size(); ++i)
        order.emplace(keys[i], i);
    for (auto [row, i] : order) {
        for (auto c : row)
            cout << int(c) << ' ';
        cout << show(a[i]) << ' ' << show(b[i]) << '\n';
    }
    if (!cout.flush())
        throw runtime_error("write error");
} catch (const std::exception &e) {
    std::cerr << e.what() << '\n';
    return 1;
}
