// Refine the neutral decimal prefix graph, then find incoming upper bounds.
// Python rebuilds the tree and checks every inequality independently.
#include <algorithm>
#include <array>
#include <bit>
#include <cstdint>
#include <iostream>
#include <stdexcept>
#include <string>
#include <vector>

namespace {
using namespace std;
using Code = __uint128_t; // 19^30 fits, including a leading sum of 18.
constexpr int phases = 12, depth = 30, missing = -100000000;
constexpr char growth[] = "000100010001", complemented[] = "001010110101";
constexpr char alphabet[] = "0123456789ABCDEFGHI";

void check(bool ok, const char *why) {
    if (!ok)
        throw runtime_error(why);
}
struct Arc {
    int dest, removed;
    bool operator==(const Arc &) const = default;
};
struct Node {
    Code code;
    int phase, size, child = -1, count = 0;
    Arc edge[2]{};
    int value = 0, index = -1, low = 0;
    bool active = false;
    int degree() const { return child == -1 ? count : size ? 19 : 9; }
};
struct Price {
    int round, pair;
    int move(int i, int r) const { return (i == 11 ? round : 0) - pair * r; }
};
constexpr Price base{2, 1}, improved{167, 83};
struct Graph {
    vector<Node> nodes;
    array<vector<int>, phases> postorder;
    void split(int id) {
        if (nodes[id].child >= 0)
            return;
        auto n = nodes[id];
        check(n.size < depth && nodes.size() < 14000000, "tree size limit");
        nodes[id].child = int(nodes.size());
        for (int z = n.size ? 0 : 10; z < 19; ++z)
            nodes.push_back({n.code * 19 + z, n.phase, n.size + 1});
    }
    void read(bool refine) {
        nodes.reserve(refine ? 12000000 : 4400000);
        for (int i = 0; i < phases; ++i)
            nodes.push_back({0, i, 0});
        for (int i = 0; i < phases; ++i)
            split(i);
        int i;
        string word;
        while (cin >> i) {
            check(i >= 0 && i < phases && bool(cin >> word), "bad prefix");
            int a = i;
            for (char d : word) {
                int v = d >= '0' && d <= '9' ? d - '0' : d >= 'A' && d <= 'I' ? d - 'A' + 10 : -1;
                int off = a == i ? 10 : 0;
                check(v >= off, "bad sum");
                a = nodes[a].child + v - off;
                split(a);
            }
        }
        check(cin.eof(), "input error");
    }
    string spell(const Node &n) const {
        Code w = n.code;
        string s(n.size, '0');
        for (int j = n.size; j-- > 0;) {
            s[j] = alphabet[w % 19];
            w /= 19;
        }
        return s;
    }
    // Use both possible carries into the known high block. A growth step
    // inserts a high zero after subtraction of the old power of ten.
    template <class F> void outputs(const Node &n, F emit) const {
        int q[depth], lo[depth], hi[depth + 1] = {};
        int i = n.phase, j = (i + 1) % phases, h = growth[i] - '0', k = n.size;
        Code w = n.code;
        for (int t = k; t-- > 0;) {
            q[t] = w % 19;
            w /= 19;
        }
        int c = 0;
        for (int t = 0; t < k; ++t) {
            lo[t] = (q[t] + c) % 10;
            c = (q[t] + c) / 10;
        }
        for (int bit : {0, 1}) {
            c = bit;
            for (int t = k; t-- > 0;) {
                hi[t + h] = (q[t] + c) % 10;
                c = (q[t] + c) / 10;
            }
            int z[depth], r = 0;
            for (int t = 0; t < k; ++t) {
                int y = lo[t] + hi[t];
                z[t] = complemented[i] == complemented[j] ? y : 18 - y;
            }
            while (r < k && z[r] == 9)
                ++r;
            if (r < k) {
                if (z[r] < 10)
                    continue;
                z[r] -= 10; // Only nine children below each phase root.
            }
            emit(j, r, z + r, k - r);
        }
    }
    void collect(int a) {
        Node &n = nodes[a];
        n.count = 0;
        n.value = 0;
        n.index = -1;
        n.active = false;
        if (n.child >= 0) {
            for (int j = 0; j < n.degree(); ++j)
                collect(n.child + j);
        } else {
            outputs(n, [&](int at, int r, const int *w, int k) {
                for (int t = 0; t < k && nodes[at].child >= 0; ++t)
                    at = nodes[at].child + w[t];
                Arc e{at, r};
                if (!n.count || !(n.edge[0] == e))
                    n.edge[n.count++] = e;
            });
        }
        postorder[n.phase].push_back(a);
    }
    void rebuild() {
        for (int i = 0; i < phases; ++i) {
            postorder[i].clear();
            collect(i);
        }
    }
    // Compute upper bounds on future rewards by monotone iteration. The
    // graph includes cost-zero arcs from each parent to all its children.
    void potential(Price price) {
        for (auto &n : nodes)
            n.value = 0;
        for (int pass = 0; pass < 150; ++pass) {
            bool changed = false;
            for (int i = phases; i-- > 0;) {
                for (int a : postorder[i]) {
                    Node &n = nodes[a];
                    int value = n.value;
                    if (n.child >= 0) {
                        for (int j = 0; j < n.degree(); ++j)
                            value = max(value, nodes[n.child + j].value);
                    } else {
                        for (int j = 0; j < n.count; ++j) {
                            auto e = n.edge[j];
                            value = max(value, nodes[e.dest].value + price.move(i, e.removed));
                        }
                    }
                    if (value > n.value) {
                        n.value = value;
                        changed = true;
                    }
                }
            }
            if (!changed)
                return;
        }
        throw runtime_error("positive cycle or potential not stable");
    }
    // A zero-cost cycle lies wholly in the tight subgraph. Tarjan's
    // algorithm runs on explicit stacks to avoid a process-stack limit.
    int refine(int limit) {
        struct Frame {
            int a, next;
        };
        vector<Frame> dfs;
        vector<int> active, splitList, leaves;
        int stamp = 0, components = 0;
        auto push = [&](int a) {
            auto &n = nodes[a];
            n.index = n.low = stamp++;
            n.active = true;
            active.push_back(a);
            dfs.push_back({a, 0});
        };
        for (int root = 0; root < int(nodes.size()); ++root) {
            if (nodes[root].index != -1)
                continue;
            push(root);
            while (!dfs.empty()) {
                auto &[a, t] = dfs.back();
                auto &n = nodes[a];
                if (t < n.degree()) {
                    int k = t++, v = n.child + k, cost = 0;
                    if (n.child < 0) {
                        v = n.edge[k].dest;
                        cost = base.move(n.phase, n.edge[k].removed);
                    }
                    if (n.value != cost + nodes[v].value)
                        continue;
                    if (nodes[v].index < 0)
                        push(v);
                    else if (nodes[v].active)
                        n.low = min(n.low, nodes[v].index);
                    continue;
                }
                if (n.low == n.index) {
                    bool cycle = active.back() != a; // No self-loops.
                    int shortest = depth;
                    leaves.clear();
                    while (true) {
                        int v = active.back();
                        active.pop_back();
                        auto &b = nodes[v];
                        b.active = false;
                        if (cycle && b.child < 0) {
                            leaves.push_back(v);
                            shortest = min(shortest, b.size);
                        }
                        if (v == a)
                            break;
                    }
                    if (cycle) {
                        ++components;
                        for (int v : leaves) {
                            int d = nodes[v].size;
                            if (d <= shortest + 1 && d < limit)
                                splitList.push_back(v);
                        }
                    }
                }
                dfs.pop_back();
                if (!dfs.empty()) {
                    auto &parent = nodes[dfs.back().a];
                    parent.low = min(parent.low, n.low);
                }
            }
        }
        cerr << nodes.size() << " nodes, " << components << " tight components, "
             << splitList.size() << " splits\n";
        for (int a : splitList)
            split(a);
        return !components ? 0 : splitList.empty() ? -1 : 1;
    }
    // Retain just enough internal vertices to certify the improved
    // potential. An insufficient source prefix must itself be split.
    void compress() {
        vector<unsigned char> keep(nodes.size());
        vector<int> pending;
        auto visit = [&](int a) {
            if (keep[a])
                return;
            keep[a] = 1;
            const auto &n = nodes[a];
            check(n.child >= 0, "insufficient refinement");
            for (int j = 0; j < n.degree(); ++j)
                pending.push_back(n.child + j);
        };
        for (int i = 0; i < phases; ++i)
            visit(i);
        for (size_t u = 0; u < pending.size(); ++u) {
            int a = pending[u];
            if (keep[a])
                continue;
            auto &n = nodes[a];
            int needed[2 * depth], len = 0;
            bool splitSource = false;
            outputs(n, [&](int at, int r, const int *w, int k) {
                int delta = improved.move(n.phase, r);
                for (int j = 0; nodes[at].value + delta > n.value; ++j) {
                    if (j >= k || nodes[at].child < 0) {
                        splitSource = true;
                        return;
                    }
                    needed[len++] = at;
                    at = nodes[at].child + w[j];
                }
            });
            if (splitSource)
                visit(a);
            else
                for (int j = 0; j < len; ++j)
                    visit(needed[j]);
        }
        for (int i = 0; i < phases; ++i)
            for (int a : postorder[i]) {
                if (!keep[a] || a == i)
                    continue;
                auto &n = nodes[a];
                if (none_of(keep.begin() + n.child, keep.begin() + n.child + n.degree(),
                            [](auto x) { return x; }))
                    cout << i << " " << spell(n) << "\n";
            }
    }
    void partition() {
        int limit = 15;
        for (int pass = 0; pass < 60; ++pass) {
            rebuild();
            potential(base);
            int status = refine(limit);
            if (status < 0) {
                check(limit < depth, "cycle at maximum depth");
                limit = depth;
            }
            if (!status) {
                potential(improved);
                compress();
                return;
            }
        }
        throw runtime_error("too many refinements");
    }
    // One signed 32-bit label per vertex, in allocation order. Repeat for
    // each starting phase. Missing values represent unreachable vertices.
    void incoming(int start) {
        static_assert(endian::native == endian::little);
        vector<int32_t> labels(nodes.size(), missing);
        array<vector<int>, phases> queue;
        auto relax = [&](int a, int v) {
            if (labels[a] >= v)
                return;
            labels[a] = v;
            auto &n = nodes[a];
            if (!n.active) {
                n.active = true;
                queue[n.phase].push_back(a);
            }
        };
        relax(start, 0);
        for (int step = 0; step < 2500; ++step) {
            int i = (start + step) % phases;
            auto &w = queue[i];
            if (w.empty()) {
                cout.write(reinterpret_cast<const char *>(labels.data()),
                           labels.size() * sizeof(int32_t));
                cerr << "phase " << start << ", " << step << " layers\n";
                return;
            }
            for (size_t j = 0; j < w.size(); ++j) {
                int a = w[j], v = labels[a];
                auto &n = nodes[a];
                n.active = false;
                if (n.child >= 0) {
                    for (int k = 0; k < n.degree(); ++k)
                        relax(n.child + k, v);
                } else
                    for (int k = 0; k < n.count; ++k) {
                        auto e = n.edge[k];
                        relax(e.dest, v + improved.move(i, e.removed));
                    }
            }
            w.clear();
        }
        throw runtime_error("incoming scores did not stabilize");
    }
};
} // namespace
int main(int argc, char **argv) try {
    ios::sync_with_stdio(false);
    cin.tie(nullptr);
    check(argc == 2, "decimal_rate partition | incoming");
    string mode = argv[1];
    check(mode == "partition" || mode == "incoming", "bad mode");
    Graph graph;
    graph.read(mode == "partition");
    if (mode == "partition")
        graph.partition();
    else {
        graph.rebuild();
        for (int i = 0; i < phases; ++i)
            graph.incoming(i);
    }
    check(bool(cout.flush()), "write failed");
} catch (const exception &e) {
    cerr << e.what() << '\n';
    return 1;
}
