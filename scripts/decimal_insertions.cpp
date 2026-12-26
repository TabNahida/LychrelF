// Exact exterior insertions and runs of complete half matches through twelve steps.
// Enumerate all bit strings directly, with no symmetry or lookahead.
// Python uses endpoint necklaces and the general paired-column implementation.
#include <algorithm>
#include <array>
#include <iostream>
#include <map>
#include <set>
#include <stdexcept>
#include <string>
#include <utility>
#include <vector>
#include <gmpxx.h>

using namespace std;

namespace {
using Cut = pair<int, string>;      // little-endian schedule, letter encoding (a,d)
using Row = vector<pair<int, int>>; // label, destination

void require(bool ok) {
    if (!ok)
        throw runtime_error("failed insertion audit");
}

int offset(int g, int c) {
    return g ? c / 2 - 1 : -(c / 2);
}

// Fixed-width arithmetic, including empty input. A failed step is terminal.
bool advance_middle(const Cut &cut, string &x) {
    for (int i = 0; i < int(cut.second.size()); ++i) {
        int g = (cut.first >> i) & 1, c = cut.second[i] - 'a';
        int d = c & 1;
        string y(x.size() + g, '0');
        for (size_t j = x.size(); j;) {
            --j;
            int sum = d + (x[j] - '0') + (x[x.size() - 1 - j] - '0');
            y[j + g] += sum % 10;
            d = sum / 10;
        }
        d += offset(g, c);
        if (d < 0 || d >= (g ? 10 : 1))
            return false;
        if (g)
            y[0] += d;
        x.swap(y);
    }
    return true;
}

struct Exterior {
    map<Cut, int> ids;
    vector<Cut> nodes;
    vector<Row> edges;
    int number(const Cut &cut) {
        auto [it, inserted] = ids.emplace(cut, int(nodes.size()));
        if (inserted)
            nodes.push_back(cut);
        return it->second;
    }

    void walk(int src, const Cut &cut, int first_sum, int sum, int i, string &inner) {
        int g = (cut.first >> i) & 1;
        int a = 0, d = 0;
        if (src) {
            int c = cut.second[i] - 'a';
            a = offset(g, c);
            d = c & 1;
        }
        int lo = (sum + d) % 10, D = (sum + d) / 10;
        for (int h = int(!src); h < 10; ++h) {
            int A = sum + 10 * a - (g ? 10 : 1) * h;
            if (A < -1 || A >= (g ? 10 : 1))
                continue;
            inner[i] = 'a' + 2 * (g ? A + 1 : -A) + D;
            if (i + 1 < int(inner.size())) {
                walk(src, cut, first_sum, h + lo, i + 1, inner);
            } else if (h + lo == first_sum) {
                int v = number({cut.first, inner});
                edges[src].emplace_back(h * 10 + lo, v);
            }
        }
    }

    explicit Exterior(int period) {
        number({-1, {}});
        string inner(period, 'a');
        for (size_t u = 0; u < nodes.size(); ++u) {
            edges.emplace_back();
            Cut cut = nodes[u];
            int first = u ? cut.first : 0, last = u ? cut.first : (1 << period) - 1;
            for (cut.first = first; cut.first <= last; ++cut.first)
                for (int q = 0; q <= 18; ++q)
                    walk(int(u), cut, q, q, 0, inner);
            set<int> unique;
            for (auto [_, v] : edges[u])
                require(unique.insert(v).second);
        }
    }
};

struct Counts {
    mpz_class exact, weighted;
    void increase(const Counts &other, int multiplicity = 1) {
        exact += other.exact;
        weighted += other.weighted * multiplicity;
    }
};

void census(const Exterior &graph) {
    size_t n = graph.nodes.size();
    vector<string> outputs(n);
    for (size_t i = 1; i < n; ++i) {
        string y;
        if (advance_middle(graph.nodes[i], y) && y.size() == 4)
            outputs[i] = y;
    }
    vector<Counts> ways(n);
    ways[0] = {1, 1};
    for (int d = 1; d <= 200; ++d) {
        vector<Counts> after(n);
        for (size_t u = 0; u < n; ++u)
            if (ways[u].exact != 0) {
                for (auto [label, v] : graph.edges[u]) {
                    int q = label / 10 + label % 10;
                    after[v].increase(ways[u], min(q + 1, 19 - q) - int(!u && q <= 9));
                }
            }
        size_t states = 0;
        bool stable = true;
        map<string, array<Counts, 2>> result;
        for (size_t i = 1; i < n; ++i) {
            bool active = after[i].exact != 0;
            if (active != (ways[i].exact != 0))
                stable = false;
            if (!active)
                continue;
            ++states;
            if (!outputs[i].empty())
                result[outputs[i]][graph.nodes[i].first & 1].increase(after[i]);
        }
        cout << "S " << d << " " << states << " " << stable << " " << result.size() << "\n";
        if (d == 200) {
            for (const auto &[word, c] : result)
                cout << "V " << word << " " << c[0].exact << " " << c[1].exact << " "
                     << c[0].weighted << " " << c[1].weighted << "\n";
        }
        ways = move(after);
    }
}

// At all spacings except eight the whole vector of path counts repeats.
// Output the number of label strings and middle digits surviving k rounds.
void profile(const vector<Row> &edges, const vector<array<int, 11>> &life) {
    using Level = map<int, mpz_class>;
    Level level{{0, 1}};
    vector<Level> history{level};
    for (int d = 1; d <= 150; ++d) {
        Level next;
        for (const auto &[u, n] : level)
            for (auto [_, v] : edges[u])
                next[v] += n;
        auto it = find(history.begin(), history.end(), next);
        if (it != history.end()) {
            cout << "R " << d << " " << it - history.begin() << "\n";
            return;
        }
        cout << "L " << d << " " << next.size();
        for (int m = 0; m < 2; ++m) {
            vector<mpz_class> totals;
            for (const auto &[v, n] : next)
                for (int c = m; c < (m ? 11 : 1); ++c) {
                    int end = life[v][c];
                    if (int(totals.size()) < end)
                        totals.resize(end);
                    for (int k = 0; k < end; ++k)
                        totals[k] += n;
                }
            cout << " " << totals.size();
            for (const auto &n : totals)
                cout << " " << n;
        }
        cout << "\n";
        history.push_back(next);
        level = move(next);
    }
    throw runtime_error("no repeating count vector");
}

// Subset construction allows a different schedule and a different cut each round.
// The label is a sum, or the actual pair if both ends are required verbatim.
void repeats(const Exterior &graph, bool sums, bool more = false) {
    map<vector<int>, int> ids;
    vector<vector<int>> sets;
    vector<Row> edges;
    auto number = [&](const vector<int> &key) {
        auto [it, inserted] = ids.emplace(key, int(sets.size()));
        if (inserted)
            sets.push_back(key);
        return it->second;
    };
    number({0});
    size_t arcs = 0;
    for (size_t i = 0; i < sets.size(); ++i) {
        map<int, set<int>> choices;
        for (int u : sets[i])
            for (auto [q, v] : graph.edges[u])
                choices[sums ? q / 10 + q % 10 : q].insert(v);
        edges.emplace_back();
        for (const auto &[q, vs] : choices)
            edges.back().emplace_back(q, number(vector<int>(vs.begin(), vs.end())));
        arcs += edges.back().size();
    }
    cout << "D " << sums << " " << sets.size() << " " << arcs << "\n";
    vector<array<int, 2>> height(sets.size());
    vector<array<int, 11>> life(sets.size());
    for (int m = 0; m <= 1; ++m) {
        vector<int> survivor;
        for (size_t i = 1; i < sets.size(); ++i) {
            for (int c = 0; c < (m ? 10 : 1); ++c) {
                string x(m, char('0' + c));
                int length = 0;
                while (true) {
                    string next;
                    bool found = false;
                    for (int u : sets[i]) {
                        string y = x;
                        if (advance_middle(graph.nodes[u], y)) {
                            require(!found);
                            found = true;
                            next = move(y);
                        }
                    }
                    if (!found)
                        break;
                    x = move(next);
                    require(++length <= 100);
                    if (survivor.size() < size_t(length))
                        survivor.push_back(0);
                    ++survivor[length - 1];
                }
                height[i][m] = max(height[i][m], length);
                life[i][m + c] = length;
            }
        }
        cout << "P " << sums << " " << m;
        for (int n : survivor)
            cout << " " << n;
        cout << "\n";
    }
    if (more) {
        profile(edges, life);
        return;
    }
    set<int> layer{0};
    for (int d = 1; d <= 500; ++d) {
        set<int> next;
        array<int, 2> best{};
        for (int u : layer)
            for (auto [_, v] : edges[u])
                next.insert(v);
        for (int v : next)
            for (int m = 0; m <= 1; ++m)
                best[m] = max(best[m], height[v][m]);
        cout << "B " << sums << " " << d << " " << next.size() << " " << best[0] << " " << best[1]
             << "\n";
        if (next == layer)
            return;
        layer = move(next);
    }
    throw runtime_error("unsettled subsets");
}
} // namespace

int main(int argc, char **argv) {
    try {
        if (argc == 2 && string(argv[1]) == "--other") {
            for (int p = 1; p <= 12; ++p) {
                if (p == 8)
                    continue;
                Exterior g(p);
                cout << "T " << p << "\n";
                repeats(g, false, true);
                repeats(g, true, true);
            }
            return 0;
        }
        if (argc != 1)
            throw invalid_argument("use --other for the smaller tables");
        Exterior graph(8);
        census(graph);
        repeats(graph, false);
        repeats(graph, true);
        return 0;
    } catch (const exception &error) {
        cerr << error.what() << "\n";
        return 1;
    }
}
