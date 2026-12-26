// Finite radial lookahead for an arbitrary number of temporal windings.
// Independently checked by alternating_strips.py, using carry bits.
#include "paired_graph.hpp"

namespace {
using namespace paired;
using EdgeKey = std::array<int, 11>;

struct Edge {
    int from, to;
    Mode second;
    int a, z; // a negative first cut means a single column
    EdgeKey first;
};

void trim(vector<Edge> &edges, int n) {
    // Tarjan, with an explicit stack. Parallel edges retain their labels.
    vector<vector<int>> adj(n);
    for (auto &e : edges)
        adj[e.from].push_back(e.to);
    vector<int> index(n, -1), low(n), part(n, -1), stack;
    vector<std::pair<int, size_t>> path;
    int clock = 0;
    auto enter = [&](int u) {
        low[u] = index[u] = clock++;
        stack.push_back(u);
        path.emplace_back(u, 0);
    };
    for (int v = 0; v < n; v++) {
        if (index[v] >= 0)
            continue;
        enter(v);
        while (!path.empty()) {
            auto &[u, j] = path.back();
            if (j < adj[u].size()) {
                int w = adj[u][j++];
                if (index[w] < 0)
                    enter(w);
                else if (part[w] < 0)
                    low[u] = std::min(low[u], index[w]);
                continue;
            }
            if (index[u] == low[u]) {
                int w;
                do {
                    w = stack.back();
                    stack.pop_back();
                    part[w] = u;
                } while (u != w);
            }
            int h = low[u];
            path.pop_back();
            if (!path.empty()) {
                int parent = path.back().first;
                low[parent] = std::min(low[parent], h);
            }
        }
    }
    std::erase_if(edges, [&](auto &e) { return part[e.from] != part[e.to]; });
}

void solve(int b, int depth, int size, bool first) {
    require(b >= 3 && b <= 16 && depth >= 1 && depth <= 30 && size >= 1 && size < 5000, "window");
    Rules rules(b);
    const auto &o = rules.columns[O];
    auto code = [](const Column &c, int x, int y) {
        require(x >= -1 && x < c.up && y >= c.bottom && y <= 1, "bad cut");
        return c.code(x, y);
    };
    vector<Edge> edges;
    for (int i = 0; i < size; i++) {
        int u, v, a, d, z, c;
        char t;
        require(bool(std::cin >> u >> v >> t >> a >> d >> z >> c) && u >= 0 && v >= 0 && u < 5000 &&
                    v < 5000 && string("HLohl").find(t) != string::npos,
                "bad edge");
        Mode kind = t == 'o' ? O : (t == 'H' || t == 'h' ? H : L);
        edges.push_back(
            {u, v, kind, t >= 'a' ? -1 : code(o, a, d), code(rules.columns[kind], z, c), {i}});
    }
    int radix = 2 * b - 1;
    vector<vector<Move>> identity(radix);
    for (int q = 0; q < radix; q++)
        identity[q].push_back({q, -1, 0, 0});
    for (int k = 0; k < depth; k++) {
        vector<Edge> next;
        std::unordered_map<int, int> ids;
        auto id = [&](int u) { return ids.try_emplace(u, int(ids.size())).first->second; };
        for (const auto &e : edges) {
            const auto &col = rules.columns[e.second];
            for (int q = 0; q < radix; q++)
                for (auto m : (e.a < 0 ? identity[q] : o.edges[e.a][q])) {
                    for (auto t : col.edges[e.z][m.sum]) {
                        if (first && k == 0 && ((e.a >= 0 && !m.high) || !t.high))
                            continue;
                        auto tag = e.first;
                        if (!k) {
                            auto [a, d] = e.a < 0 ? Cut{0, 0} : o.cut(m.next);
                            auto [z, c] = col.cut(t.next);
                            tag = {tag[0], q, t.sum, a, d, z, c, m.high, m.low, t.high, t.low};
                        }
                        next.push_back({id(radix * e.from + q), id(radix * e.to + t.sum), e.second,
                                        m.next, t.next, tag});
                        require(next.size() <= 5000000, "window too large, no decision");
                    }
                }
        }
        auto count = next.size();
        trim(next, int(ids.size()));
        std::set<EdgeKey> labels;
        for (auto &e : next)
            labels.insert(e.first);
        std::cout << ids.size() << ' ' << count << ' ' << next.size() << ' ' << labels.size()
                  << '\n';
        for (const auto &row : labels) {
            for (auto z : row)
                std::cout << z << ' ';
            std::cout << '\n';
        }
        edges.swap(next);
    }
}
} // namespace

int main() try {
    int b, d, n, root;
    while (std::cin >> b >> d >> n >> root)
        solve(b, d, n, root);
    return 0;
} catch (const std::exception &e) {
    std::cerr << e.what() << '\n';
    return 1;
}
