// Decide when the same high carry bits can be read at two different phases.
// The inner sums are never required to close at either end of a time window.
#include "decimal_layers.hpp"
#include "decimal_trie.hpp"

#include <charconv>
#include <iostream>
#include <set>
#include <string>
#include <string_view>

using namespace decimal_trie;
namespace dl = decimal_layers;
namespace {
constexpr int cycleSize = 32, first = 48, last = 112, horizon = 160;
array<int, cycleSize> gains{};

void prepare() {
    initialize();
    int i = 0;
    for (char c : string_view(W)) {
        if (c == '1')
            ++gains.at(i);
        else
            ++i;
    }
    require(i == cycleSize, "wrong flat count");
}

int next_head(int x, int phase, int d) {
    if (gains[phase % cycleSize] % 2)
        x = adv(x, 1, 0);
    return adv(x, 0, d);
}

// The two sums are ordered by phase, not by magnitude. At time zero
// simultaneous complementation lets the first sum be chosen below nine.
Graph start(int r) {
    Graph g(horizon + 1);
    for (int t = 0; t <= horizon; ++t)
        for (int x = 0; x < (t ? 19 : 9); ++x)
            for (int y = 0; y < 19; ++y) {
                Edge v{19 * x + y, -1, -1};
                if (t < horizon && x != 9 && y != 9)
                    for (int d = 0; d <= 1; ++d) {
                        int i = next_head(x, t, d), j = next_head(y, t + r, d);
                        if (i != 9 && j != 9)
                            v[1 + d] = 19 * i + j;
                    }
                g[t].push_back(v);
            }
    return reduce(g);
}

U inner(Trie &p, U a, int x, int phase, int d) {
    for (int n = gains[phase % cycleSize]; n; --n) {
        a = p.image(a, 1, cut(x, 1, 0));
        if (!a)
            return 0;
        x = adv(x, 1, 0);
    }
    return p.image(a, 0, cut(x, 0, d));
}

// Add a constraint on the language of the given acyclic graph, then
// minimize by labelled suffixes. No path count is needed.
Graph restrict_to(const Graph &g, int r, int k) {
    Trie p(6000000);
    U root = p.full(k - 1);
    Graph result(horizon + 1);
    vector<State> layer, out;
    for (U i = 0; i < g[0].size(); ++i)
        layer.push_back({i, root, root});
    for (int t = 0; t <= horizon; ++t) {
        out.clear();
        unordered_map<State, int, Hash> ids;
        for (auto [v, a, b] : layer) {
            auto e = g[t].at(v);
            int x = e[0] / 19, y = e[0] % 19;
            Edge next{e[0], -1, -1};
            for (int d = 0; d < 2; ++d) {
                int i = e[1 + d];
                if (i < 0)
                    continue;
                auto u = inner(p, a, x, t, d);
                if (!u)
                    continue;
                auto w = inner(p, b, y, t + r, d);
                if (!w)
                    continue;
                State s{U(i), u, w};
                auto [it, fresh] = ids.emplace(s, out.size());
                if (fresh)
                    out.push_back(s);
                next[1 + d] = it->second;
            }
            result[t].push_back(next);
        }
        if (p.un.size() > 1800000)
            p.un.clear();
        if (p.memo.size() > 3500000)
            p.memo.clear();
        layer.swap(out);
    }
    return reduce(result);
}

using Word = pair<int, string>;
using Words = set<Word>;

void insert_both(Words &out, int x, string w) {
    out.emplace(x, w);
    for (auto &b : w)
        b = b == '1' ? '0' : '1';
    out.emplace(360 - x, move(w));
}

void interval(const Graph &g, int t, int v, int x, string &w, Words &out) {
    if (t == last) {
        insert_both(out, x, w);
        return;
    }
    auto e = g[t].at(v);
    for (int d = 0; d <= 1; ++d)
        if (e[d + 1] >= 0) {
            w.push_back('0' + d);
            interval(g, t + 1, e[d + 1], x, w, out);
            w.pop_back();
        }
}

Words coarse(int r) {
    Graph g = restrict_to(restrict_to(start(r), r, 4), r, 5);
    Words z;
    string w;
    for (int i = 0; i < int(g[first].size()); ++i)
        interval(g, first, i, g[first][i][0], w, z);
    return z;
}

struct Free {
    int depth = 10;
    U allowed(int, int) const { return dl::all_sums; }
};

// Expand one record back to decimal time, including all growth rows.
dl::Graph timeline(int x, int phase, const string &w) {
    dl::Graph g(0);
    auto add = [&](int d, int u, int v) {
        g.rows.back().edges.push_back({0, 0, U(dl::encode(d, u, v))});
        g.rows.emplace_back();
    };
    for (char c : w) {
        for (int i = gains[phase % cycleSize]; i; --i) {
            add(10, x % 10, x / 10);
            x = adv(x, 1, 0);
        }
        add(1, '0' - c, x / 10);
        x = adv(x, 0, c - '0');
        require(x != 9, "inactive word");
        ++phase;
    }
    return g;
}

bool supported(int x, const string &w, int r, int k) {
    auto a = timeline(x / 19, first, w), b = timeline(x % 19, first + r, w);
    Free f;
    for (auto g : {&a, &b}) {
        for (int j = 2; j < k; ++j)
            if (!dl::Lift(*g, f, j).apply(2000000))
                return false;
        if (!dl::Lift(*g, f, k).pass())
            return false;
    }
    return true;
}

Word tail(const Word &w, int r) {
    int a = w.first / 19, b = w.first % 19;
    for (int j = 0; j < cycleSize; ++j) {
        int d = w.second.at(j) - '0';
        a = next_head(a, first + j, d);
        b = next_head(b, first + j + r, d);
    }
    return {19 * a + b, w.second.substr(cycleSize)};
}

Word head(const Word &w) { return {w.first, w.second.substr(0, w.second.size() - cycleSize)}; }

// Keep a superset of extendible records throughout. A surviving overlap
// need not have a common choice of deeper digit sums.
int trim(Words &z, int r) {
    for (int rounds = 0;; ++rounds) {
        Words a, b;
        for (const auto &w : z) {
            a.insert(head(w));
            b.insert(tail(w, r));
        }
        bool changed = erase_if(
            z, [&](const Word &w) { return !b.contains(head(w)) || !a.contains(tail(w, r)); });
        if (!changed)
            return rounds;
    }
}

Words extend(const Words &z, int r) {
    map<Word, vector<string>> next;
    for (const auto &w : z)
        next[head(w)].push_back(w.second.substr(w.second.size() - cycleSize));
    Words out;
    for (const auto &w : z)
        for (const auto &v : next.at(tail(w, r)))
            out.emplace(w.first, w.second + v);
    return out;
}

void search(int r) {
    Words z = coarse(r);
    for (auto [k, n] : {pair{5, 64}, {7, 64}, {7, 96}, {7, 128}, {8, 128}, {9, 128}}) {
        if (z.empty())
            break;
        if (int(z.begin()->second.size()) != n)
            z = extend(z, r);
        auto before = z.size();
        if (k > 5) {
            Words keep;
            for (const auto &[x, w] : z)
                if (x / 19 < 9 && supported(x, w, r, k))
                    insert_both(keep, x, w);
            z.swap(keep);
        }
        auto valid = z.size();
        int rounds = trim(z, r);
        cout << "stage " << r << " " << k << " " << n << " " << before << " " << valid << " "
             << rounds << " " << z.size() << '\n';
        for (const auto &[x, w] : z)
            cout << x << " " << w << '\n';
    }
    require(z.empty(), "unclassified phase");
}

} // namespace

int main(int argc, char **argv) try {
    require(argc == 2, "usage: decimal_alignment OFFSET");
    string_view arg(argv[1]);
    int r = 0;
    auto end = arg.data() + arg.size();
    auto [p, ec] = from_chars(arg.data(), end, r);
    require(ec == errc() && p == end && r >= 1 && r <= 16, "expected an offset from 1 to 16");
    prepare();
    search(r);
} catch (const exception &e) {
    cerr << e.what() << '\n';
    return 1;
}
