// Finite and unbounded checks for decimal returns with moving endpoints.
// The inverse search is exact after the final fixed-width additions. In
// the unbounded case only the layer projections are sent to the checker.
#include "paired_join.hpp"
#include <compare>
#include <numeric>
#include <utility>

namespace {
using namespace std;
using lychrel::joins::Cut;
using lychrel::joins::Gate;
using lychrel::joins::Group;
using lychrel::joins::Id;
using lychrel::joins::U;

void require(bool ok, const char *msg) {
    if (!ok)
        throw runtime_error(msg);
}
template <class T> void unique_sort(vector<T> &v) {
    sort(v.begin(), v.end());
    v.erase(unique(v.begin(), v.end()), v.end());
}
int read(int low, int high) {
    int v;
    require(bool(cin >> v) && low <= v && v <= high, "bad input");
    return v;
}

using Prefix = uint64_t; // first pair in the units place, at most eleven pairs
constexpr auto powers(int b) {
    array<int64_t, 19> p{1};
    for (int i = 1; i <= (b == 10 ? 18 : 11); ++i)
        p[i] = b * p[i - 1];
    return p;
}
constexpr auto dec = powers(10), radix = powers(19);
struct Branch {
    int depth, phase;
    array<Cut, 12> cuts;
    array<vector<pair<int, Prefix>>, 2> next;
    // live[f][t] tests only the seven outer sums, with no inner arithmetic.
    bool live[2][9]{};
    bool gain(int i) const { return (phase + i) % 4 == 3; }
};
struct Search {
    vector<Branch> rows;
    map<array<int, 4>, vector<Prefix>> memo;

    void input() {
        rows.resize(read(1, 100000));
        for (auto &r : rows) {
            r.depth = read(71, 79);
            r.phase = read(0, 11);
            for (int i = 0; i < 12; i++)
                r.cuts[i] = {read(-1, r.gain(i) ? 9 : 0), read(0, 1)};
            for (int f : {0, 1}) {
                r.live[f][1] = true;
                for (int n = read(0, int(rows.size())); n-- > 0;) {
                    int v = read(0, int(rows.size()) - 1);
                    Prefix q = read(0, 18);
                    if (f)
                        q += 19 * read(0, 18);
                    r.next[f].emplace_back(v, q);
                }
            }
        }
        for (int t = 2; t <= 8; t++)
            for (auto &r : rows)
                for (int f : {0, 1})
                    for (auto [v, q] : r.next[f])
                        if (rows[v].live[1 - f][t - 1])
                            r.live[f][t] = true;
    }

    // Solve high + low = wanted, low = q + b - 10C. At a growth
    // step high = a + h, otherwise high = q + 10a + h.
    static void undo(vector<Prefix> &out, bool gain, Cut cut, int k, Prefix word, int j = 0,
                     Prefix prefix = 0) {
        if (j == k) {
            out.push_back(prefix);
            return;
        }
        auto [a, b] = cut;
        int wanted = word % 19;
        for (int h : {0, 1})
            for (int c : {0, 1}) {
                int x = wanted - b + 10 * c - (gain ? a : 10 * a) - h;
                if (!gain && x % 2)
                    continue;
                int q = gain ? x : x / 2, high = gain ? a + h : q + 10 * a + h;
                if (q < 0 || q > 18 || high < 0 || high > 9 || wanted < high || wanted > high + 9)
                    continue;
                int A = gain ? q - 10 * h : -h;
                if (A < -1 || A > (gain ? 9 : 0))
                    continue;
                undo(out, gain, {A, c}, k, word / 19, j + 1, prefix + q * radix[j]);
            }
    }

    const vector<Prefix> &prefixes(int z, int f, int t, int k) {
        auto [it, fresh] = memo.try_emplace({z, f, t, k});
        auto &v = it->second;
        if (!fresh)
            return v;
        if (!k) {
            v.push_back(0);
            return v;
        }
        auto &r = rows[z];
        if (t == 1) {
            require(k <= 2, "terminal alphabet");
            v.resize(radix[k]);
            iota(v.begin(), v.end(), 0);
        } else {
            int n = min(k, 1 + f);
            for (auto [j, q] : r.next[f])
                if (rows[j].live[1 - f][t - 1])
                    for (Prefix x : prefixes(j, 1 - f, t - 1, k - n))
                        v.push_back(q % radix[n] + x * radix[n]);
            unique_sort(v);
        }
        vector<Prefix> w;
        for (int i = 12; i-- > 0 && !v.empty();) {
            w.clear();
            for (auto x : v)
                undo(w, r.gain(i), r.cuts[i], k, x);
            unique_sort(w);
            w.swap(v);
        }
        return v;
    }

    // Save the possible leading sums without fixing a center. In this
    // file alone the outermost pair is most significant, so truncating
    // a prefix amounts to dividing by a power of nineteen.
    void filter(int k, int f, int t) {
        for (int z = 0; z < int(rows.size()); z++) {
            const auto &r = rows[z];
            if (r.depth > 73 || !r.live[f][t])
                continue;
            const auto &codes = prefixes(z, f, t, k);
            if (codes.empty())
                continue;
            vector<Prefix> sorted;
            sorted.reserve(codes.size());
            for (Prefix x : codes) {
                Prefix y = 0;
                for (int j = 0; j < k; j++, x /= 19)
                    y = 19 * y + x % 19;
                sorted.push_back(y);
            }
            sort(sorted.begin(), sorted.end());
            cout << z << " " << sorted.size();
            for (Prefix x : sorted)
                cout << " " << x;
            cout << "\n";
        }
        cout.flush();
        require(bool(cout), "filter output");
    }

    static int64_t symmetric(int64_t v, int width) {
        int64_t s = v;
        for (int i = 0; i < width; i++, v /= 10)
            s += (v % 10) * dec[width - 1 - i];
        return s;
    }
    bool accepts(int z, int f, int t, int width, int64_t value) const {
        auto &r = rows[z];
        for (int i = 0; i < 12; i++) {
            auto [a, b] = r.cuts[i];
            if (i)
                value = symmetric(value, width);
            value += a * dec[width] + b;
            width += r.gain(i);
            if (value < 0 || value >= dec[width])
                return false;
        }
        if (t == 1)
            return true;
        Prefix q = 0;
        for (int j = 0; j <= f; j++) {
            q += radix[j] * (value / dec[width - 1] + value % 10);
            value = value % dec[width - 1] / 10;
            width -= 2;
        }
        for (auto [v, u] : r.next[f])
            if (u == q && rows[v].live[1 - f][t - 1] &&
                accepts(v, 1 - f, t - 1, width, symmetric(value, width)))
                return true;
        return false;
    }

    void solve(int m, int t) {
        memo.clear();
        for (int f : {0, 1}) {
            int r = m + f - 1, k = r / 2;
            int64_t tried = 0;
            for (int z = 0; z < int(rows.size()); z++) {
                auto &row = rows[z];
                if (row.depth > 73 || !row.live[f][t])
                    continue;
                for (auto q : prefixes(z, f, t, k)) {
                    int64_t s = 0;
                    for (int j = 0; j < k; j++)
                        s += (q / radix[j] % 19) * (dec[j] + dec[r - 1 - j]);
                    for (int x = 0; x < (r % 2 ? 10 : 1); x++) {
                        ++tried;
                        if (accepts(z, f, t, r, s + 2 * x * dec[k]))
                            cout << "hit " << m << " " << f << " " << z << " " << q << " "
                                 << (r % 2 ? x : -1) << "\n";
                    }
                }
            }
            cout << "tested " << m << " " << f << " " << tried << "\n";
        }
    }
};

// At a low shift, a label determines the required sum. Splitting a
// vertex by this sum lets us peel the same pair in every eight-step group.
struct Arc {
    int to;
    Id label;
    auto operator<=>(const Arc &) const = default;
};
using Graph = vector<vector<Arc>>;

struct Quotient {
    Graph g;
    vector<int> image;

    explicit Quotient(Graph h) : g(move(h)), image(g.size()) {
        iota(image.begin(), image.end(), 0);
    }
    void project(const vector<int> &a, int n) {
        Graph h(n);
        for (size_t i = 0; i < g.size(); i++)
            if (a[i] >= 0)
                for (auto [j, u] : g[i])
                    if (a[j] >= 0)
                        h[a[i]].push_back({a[j], u});
        for (auto &v : h)
            unique_sort(v);
        for (auto &i : image)
            if (i >= 0)
                i = a[i];
        g.swap(h);
    }
    void trim() {
        vector<int> index(g.size(), -1);
        for (auto &v : g)
            for (auto e : v)
                index[e.to] = 0;
        int n = 0;
        for (size_t i = 0; i < g.size(); i++)
            index[i] = index[i] >= 0 && !g[i].empty() ? n++ : -1;
        project(index, n);
    }
    // Forward and backward partition refinement keep the graph small.
    // For the two layers compared for equality, use both directions with
    // edge multiplicities and the actual decimal offsets as a numbering.
    bool refine(const Group &c, bool incoming, bool both = false) {
        using Key = vector<pair<U, int>>;
        vector<int> colour(g.size());
        int count = 1;
        for (int step = 0; step < 100; step++) {
            vector<Key> signature(g.size());
            for (int i = 0; i < int(g.size()); i++)
                for (auto [j, l] : g[i]) {
                    U u = both ? c.nodes[l].x : l;
                    if (!incoming || both)
                        signature[i].emplace_back(2 * u, colour[j]);
                    if (incoming || both)
                        signature[j].emplace_back(2 * u + 1, colour[i]);
                }
            map<Key, int> ids;
            for (size_t i = 0; i < g.size(); i++) {
                auto &key = signature[i];
                if (both)
                    sort(key.begin(), key.end());
                else
                    unique_sort(key);
                key.emplace_back(~U(0), colour[i]);
                ids.try_emplace(key, 0);
            }
            int prev = count;
            count = 0;
            for (auto &[k, id] : ids)
                id = count++;
            for (size_t i = 0; i < g.size(); i++)
                colour[i] = ids.at(signature[i]);
            if (prev == count || count == int(g.size()))
                break;
        }
        if (both)
            require(count == int(g.size()), "ambiguous numbering");
        else if (count == int(g.size()))
            return false;
        project(colour, count);
        return true;
    }
    void reduce(const Group &c, int h) {
        if (h >= 11 && (h - 11) % 4 == 0)
            trim();
        for (int i = 0; i < 5; i++) {
            bool a = refine(c, false);
            bool b = refine(c, true);
            if (!a && !b)
                break;
        }
        if (h == 22 || h == 26)
            refine(c, false, true);
    }
};

struct Layers {
    static Group group() {
        vector<Gate> gates;
        for (int i = 0; i < 8; i++)
            gates.push_back({i == 0 ? Gate::L : i == 4 ? Gate::H : Gate::O, 10});
        return Group(10, move(gates));
    }
    Group c = group();
    vector<int> usable;
    bool viable(Id u) {
        if (u >= usable.size())
            usable.resize(2 * u + 1);
        int &v = usable[u];
        if (v == 0) {
            v = -1;
            for (int i = 0; i <= 18; i++)
                if (c.can(u, i)) {
                    v = 1;
                    break;
                }
        }
        return v > 0;
    }
    Graph input() {
        Graph g(read(1, 100000));
        int n = int(g.size());
        for (int i = read(1, 500000); i-- > 0;) {
            int s = read(0, n - 1), t = read(0, n - 1);
            U code = read(0, (1 << 22) - 1);
            for (int j : {0, 4})
                require(((code >> c.pos[j]) & 31) < 22, "gate");
            g[s].push_back({t, c.find(code)});
        }
        return g;
    }
    static int height(const vector<vector<int>> &edges) {
        vector<int> degree(edges.size()), queue;
        for (auto &v : edges)
            for (int j : v)
                degree[j]++;
        for (int i = 0; i < int(edges.size()); i++)
            if (!degree[i])
                queue.push_back(i);
        size_t k = 0;
        int h = 0;
        while (k < queue.size()) {
            size_t end = queue.size();
            ++h;
            while (k < end)
                for (int i : edges[queue[k++]])
                    if (!--degree[i])
                        queue.push_back(i);
        }
        require(queue.size() == edges.size(), "terminal cycle");
        return h;
    }
    void solve() {
        Graph raw = input(), earlier;
        for (int h = 0; h <= 26; h++) {
            Quotient q(move(raw));
            q.reduce(c, h);
            const auto &g = q.g;
            if (h == 22)
                earlier = g;
            if (h == 26)
                require(g == earlier, "graph did not repeat");
            // Assign a predictable row number to each (source, demand).
            vector<array<int, 19>> id(g.size());
            vector<unsigned> masks(g.size());
            int n = 0;
            int64_t links = 0;
            for (size_t i = 0; i < g.size(); i++) {
                for (auto [j, u] : g[i])
                    masks[i] |= 1u << c.nodes[u].demand;
                for (int k = 0; k < 19; k++)
                    if (masks[i] >> k & 1)
                        id[i][k] = n++;
                links += g[i].size();
            }
            vector<vector<int>> end(n);
            raw = Graph(n);
            for (size_t i = 0; i < g.size(); i++)
                for (auto [j, u] : g[i]) {
                    auto &node = c.nodes[u];
                    int s = id[i][node.demand], k = node.final;
                    if (k >= 0 && (masks[j] >> k & 1))
                        end[s].push_back(id[j][k]);
                    if (h == 26)
                        continue;
                    for (unsigned m = masks[j]; m; m &= m - 1) {
                        int t = countr_zero(m);
                        for (auto v : c.steps(u, t))
                            if (viable(v))
                                raw[s].push_back({id[j][t], v});
                    }
                }
            cout << h << " " << g.size() << " " << links << " " << height(end) << "\n";
            for (int x : q.image)
                cout << x << " ";
            cout << endl;
        }
    }
};

} // namespace

int main(int argc, char **argv) try {
    ios::sync_with_stdio(false);
    cin.tie(nullptr);
    require(argc == 2 || argc == 5, "decimal_tracking small|layers|prefixes DEPTH PARITY ROUNDS");
    string mode = argv[1];
    if (mode == "prefixes" && argc == 5) {
        int k = stoi(argv[2]), f = stoi(argv[3]), t = stoi(argv[4]);
        require(1 <= t && t <= 8 && (f == 0 || f == 1) && k >= 1 && k <= 11 &&
                    k <= 2 + (3 * (t - 1) + (t % 2 ? 0 : f)) / 2,
                "prefix options");
        Search a;
        a.input();
        a.filter(k, f, t);
    } else if (mode == "small" && argc == 2) {
        Search a;
        a.input();
        for (auto [m, t] :
             map<int, int>{{3, 2}, {4, 2}, {9, 3}, {10, 3}, {11, 4}, {13, 6}, {15, 8}})
            a.solve(m, t);
    } else if (mode == "layers" && argc == 2)
        Layers{}.solve();
    else
        throw invalid_argument("mode");
    cin >> ws;
    require(cin.eof(), "trailing input");
} catch (const exception &e) {
    cerr << e.what() << "\n";
    return 1;
}
