// Test common high carries in two neutral decimal strips over eleven blocks.
// A letter of the graph specifies a high carry on a flat step. On a growth
// step the only letter is zero. A vertex stores an unordered pair of distinct
// first sums. The input and output time layers are independent.
#include "decimal_trie.hpp"
#include <iostream>
#include <set>
using namespace std;
using namespace decimal_trie;
namespace {
constexpr int length = block * 11;
int key(int x, int y) {
    return min(x, y) * 19 + max(x, y);
}
Graph initial() {
    constexpr int s = 0, e = length;
    Graph F(e - s + 1);
    int ids[361] = {};
    int n = 0;
    for (int x = 0; x < 19; x++)
        for (int y = x + 1; y < 19; y++)
            if (x != 9 && y != 9)
                ids[key(x, y)] = n++;
    for (int t = e; t >= s; t--) {
        int g = W[t % 53] - 48;
        for (int x = 0; x < 19; x++)
            for (int y = x + 1; y < 19; y++)
                if (x != 9 && y != 9) {
                    Edge v = {key(x, y), -1, -1};
                    if (t < e)
                        for (int d = 0; d <= 1 - g; d++) {
                            int a = adv(x, g, d), b = adv(y, g, d);
                            require(a != b, "first sums merged");
                            if (a != 9 && b != 9)
                                v[d + 1] = ids[key(a, b)];
                        }
                    F[t - s].push_back(v);
                }
    }
    return F;
}

// Advance the two inner sets independently along the same label. They
// exchange places when the order of the two first sums reverses.
Graph lift(const Graph &G, int k) {
    Trie p(11500000);
    U f = p.full(k - 1);
    vector<State> s, t;
    Graph A;
    for (U i = 0; i < G[0].size(); i++)
        s.push_back({i, f, f});
    for (int u = 0; u <= length; u++) {
        int g = W[u % block] - '0';
        unordered_map<State, int, Hash> index;
        t.clear();
        A.emplace_back();
        for (auto r : s) {
            auto v = G[u].at(r.i);
            int x = v[0] / 19, y = v[0] % 19;
            Edge out = {v[0], -1, -1};
            for (int d = 0; d <= 1 - g; d++) {
                if (v[d + 1] < 0)
                    continue;
                U a = p.image(r.a, g, cut(x, g, d));
                if (!a)
                    continue;
                U b = p.image(r.b, g, cut(y, g, d));
                if (!b)
                    continue;
                int i = adv(x, g, d), j = adv(y, g, d);
                require(key(i, j) == G[u + 1].at(v[d + 1])[0], "wrong first sums");
                if (i > j)
                    swap(a, b);
                State next = {U(v[d + 1]), a, b};
                int id = index.emplace(next, index.size()).first->second;
                if (id == int(t.size()))
                    t.push_back(next);
                out[d + 1] = id;
            }
            A.back().push_back(out);
        }
        if (t.empty() && u < length) {
            require(k == 7, "premature exclusion");
            cout << "empty " << u + 1 << "\n";
            return {};
        }
        if (p.un.size() > 3000000)
            p.un.clear();
        if (p.memo.size() > 6500000)
            p.memo.clear();
        s.swap(t);
    }
    return reduce(A);
}

using Record = array<L, 4>;
void prefixes(const Graph &result, int t, int i, Record r, set<Record> &out, L &total) {
    if (t == length) {
        out.insert(r);
        total++;
        return;
    }
    auto v = result[t].at(i);
    for (int d = 0; d < 2; d++)
        if (v[1 + d] >= 0) {
            auto s = r;
            if (t < 2 * block && W[t % block] == '0')
                s[2 + t / block] = 2 * s[2 + t / block] + d;
            prefixes(result, t + 1, v[1 + d], s, out, total);
        }
}
} // namespace

int main() try {
    initialize();
    Graph f = initial();
    for (int k = 4; k <= 6; k++)
        f = lift(f, k);
    set<Record> out;
    L total = 0;
    for (U i = 0; i < f[0].size(); i++) {
        auto q = U(f[0][i][0]);
        prefixes(f, 0, i, {q / 19, q % 19, 0, 0}, out, total);
    }
    cout << "paths " << total << "\n";
    for (const auto &r : out)
        cout << "prefix " << r[0] << " " << r[1] << " " << r[2] << " " << r[3] << "\n";
    require(lift(f, 7).empty(), "seven columns still possible");
} catch (const exception &e) {
    cerr << e.what() << '\n';
    return 1;
}
