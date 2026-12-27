// Search for affine strips of seven reverse-and-add steps. All arithmetic is
// exact. The independent verifier only needs a subgraph and two subsolutions.
#include <algorithm>
#include <array>
#include <cstdint>
#include <gmpxx.h>
#include <iostream>
#include <numeric>
#include <stdexcept>
#include <unordered_map>
#include <vector>

namespace {
constexpr int p = 7, stride = 8;
using namespace std;

struct Pair {
    int q, x, y, A;
    bool good;
    // Given the output sum t and the two low carries, the allowed
    // interval for A contains one residue modulo s+1.
    Pair(int b, bool growth, int t, int a, int c, int C) {
        int s = growth ? b : 1;
        int num = s * (t - c + b * C) - b * a + s - 1;
        q = num / (s + 1) - (num % (s + 1) < 0);
        x = q + c - b * C;
        y = t - x;
        A = q + b * a - s * y;
        good = 0 <= x && x < b && 0 <= y && y < b && 0 <= q && q <= 2 * b - 2 && -1 <= A && A < s;
    }
};
struct Label {
    int a = -1, delta = 0, c = 0;
    bool operator==(const Label &) const = default;
};
using Column = array<Label, p>;

struct Hash {
    size_t operator()(const Column &v) const {
        uint64_t h = 0xff721245;
        for (auto [a, d, c] : v)
            h = (h ^ (c + 2 * (d + 9 * (a + 1)))) * 0xc6a4a7935bd1e995ULL;
        return h ^ (h >> 32);
    }
};
struct Edge {
    int v, q, d;
};
using Graph = vector<vector<Edge>>;

bool slopes(int d, int bound = stride) { return d >= 0 && d <= bound; }

struct Search {
    int b;
    vector<Column> nodes;
    Graph g;
    unordered_map<Column, int, Hash> ids;
    explicit Search(int base) : b(base) {}
    int add(const Column &v) {
        auto [it, fresh] = ids.try_emplace(v, nodes.size());
        if (fresh)
            nodes.push_back(v);
        return it->second;
    }
    void inward(const Column &x, Column &y, int i, int t, int u) {
        if (i < 0) {
            g.back().push_back({add(y), t, u - t});
            return;
        }
        auto [a, d, c] = x[i];
        bool h = i % 2 == 0;
        for (int k = 0; k < 2; k++) {
            Pair z(b, h, t, a, c, k), v(b + stride, h, u, a + d, c, k);
            if (!z.good || !v.good)
                continue;
            if ((h && d != v.y - z.y) || !slopes(v.q - z.q, 2 * stride) || !slopes(v.y - z.y) ||
                !slopes(v.x - z.x) || !slopes(v.A - z.A, stride * h))
                continue;
            y[i] = {z.A, v.A - z.A, k};
            inward(x, y, i - 1, z.q, v.q);
        }
    }

    // Keep precisely the reachable vertices admitting a return.
    Graph graph() {
        Column start{};
        for (int i = 0; i < p; i += 2)
            start[i] = {b - 1, stride, 1};
        add(start);
        for (size_t j = 0; j < nodes.size(); j++) {
            Column x = nodes[j], y{};
            g.emplace_back();
            inward(x, y, p - 1, b - 1, b + stride - 1);
        }
        vector<vector<int>> rev(g.size());
        vector<int> order = {0}, mark(g.size(), -1);
        mark[0] = 0;
        for (size_t j = 0; j < g.size(); j++)
            for (auto e : g[j])
                rev[e.v].push_back(j);
        for (size_t k = 0; k < order.size(); k++)
            for (int i : rev[order[k]])
                if (mark[i] < 0) {
                    mark[i] = order.size();
                    order.push_back(i);
                }
        Graph a(order.size());
        cout << order.size() << '\n';
        for (size_t i = 0; i < a.size(); i++) {
            for (auto [h, d, c] : nodes[order[i]])
                cout << h << ' ' << d << ' ' << c << ' ';
            for (auto e : g[order[i]])
                if (mark[e.v] >= 0)
                    a[i].push_back({mark[e.v], e.q, e.d});
            cout << a[i].size();
            for (auto e : a[i])
                cout << ' ' << e.v << ' ' << e.q << ' ' << e.d;
            cout << '\n';
        }
        return a;
    }

    // Search in the product with the four possible cuts of an ordinary
    // predecessor. Python proves that this loop works along the whole ray.
    void barrier(const Graph &a) {
        constexpr int start = 15; // vertex 0, all four bits set
        vector<int> prev(16 * a.size(), -1), arc(prev.size()), work = {start};
        prev[start] = start;
        for (size_t k = 0; k < work.size() && prev[0] < 0; k++) {
            int v = work[k];
            const auto &row = a[v / 16];
            for (size_t j = 0; j < row.size(); j++) {
                auto e = row[j];
                int next = 16 * e.v;
                for (int z = 0; z < 4; z++)
                    if (v & (1 << z))
                        for (int c = 0; c <= 1; c++) {
                            Pair u(b, false, e.q, z / 2 - 1, z % 2, c);
                            if (u.good)
                                next |= 1 << (2 * (u.A + 1) + c);
                        }
                if (prev[next] >= 0)
                    continue;
                work.push_back(next);
                prev[next] = v;
                arc[next] = j;
            }
        }
        if (prev[0] < 0)
            throw runtime_error("no barrier");
        vector<int> path;
        for (int v = 0; v != start; v = prev[v])
            path.push_back(arc[v]);
        reverse(path.begin(), path.end());
        for (int j : path)
            cout << j << ' ';
        cout << '\n';
    }

    void vector_bound(const Graph &a, bool weighted, int rate) {
        int D = weighted ? lcm(b, stride) : 1;
        vector<vector<int>> rev(a.size());
        vector<mpz_class> v(a.size()), u(a.size());
        v[0] = 1;
        auto advance = [&](int i) {
            mpz_class sum = 0;
            for (auto [j, q, d] : a[i]) {
                int weight = weighted ? min((b - abs(b - 1 - q)) * (D / b),
                                            (stride - abs(stride - d)) * (D / stride))
                                      : 1;
                mpz_addmul_ui(sum.get_mpz_t(), v[j].get_mpz_t(), weight);
            }
            return sum;
        };
        for (size_t i = 0; i < a.size(); i++)
            for (auto e : a[i])
                rev[e.v].push_back(i);
        for (int r = 0; r < 128; r++) {
            for (size_t i = 0; i < a.size(); i++)
                u[i] = advance(i);
            swap(u, v);
        }
        // Monotone relaxation from above. Drop any entry exceeding
        // (M v)_i / (D * rate/100), then reconsider its predecessors.
        vector<int> pending(a.size());
        iota(pending.begin(), pending.end(), 0);
        while (!pending.empty()) {
            vector<int> changed;
            for (int i : pending) {
                mpz_class w = 100 * advance(i) / (D * rate);
                if (w < v[i]) {
                    v[i] = w;
                    changed.insert(changed.end(), rev[i].begin(), rev[i].end());
                }
            }
            sort(changed.begin(), changed.end());
            changed.erase(unique(changed.begin(), changed.end()), changed.end());
            swap(pending, changed);
        }
        if (v[0] == 0)
            throw runtime_error("zero bound");
        for (const auto &x : v)
            cout << x << ' ';
        cout << '\n';
    }
};
} // namespace
int main() {
    std::ios::sync_with_stdio(false);
    for (int b : {26, 30}) {
        Search s(b);
        Graph g = s.graph();
        s.barrier(g);
        s.vector_bound(g, false, b == 26 ? 371 : 385);
        s.vector_bound(g, true, b == 26 ? 175 : 187);
    }
}
