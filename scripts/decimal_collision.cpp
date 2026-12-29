// Test common high carries in two neutral decimal strips over eleven blocks.
// A letter of the graph specifies a high carry on a flat step. On a growth
// step the only letter is zero. A vertex stores an unordered pair of distinct
// first sums. The input and output time layers are independent.
#include <algorithm>
#include <array>
#include <cstdint>
#include <deque>
#include <iostream>
#include <map>
#include <set>
#include <stdexcept>
#include <unordered_map>
#include <vector>
using namespace std;
using L = uint64_t;
using U = uint32_t;
using B = uint8_t;
namespace {
constexpr int block = 53, length = block * 11;
void require(bool x, const char *msg) {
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
Cell table[2][22];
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
int adv(int q, int g, int d) {
    return g ? (q + 10) % 20 : (2 * q + 1 + d) % 21;
}
int cut(int q, int g, int d) {
    return 2 * (1 + (g ? q % 10 : -d)) + q / 10;
}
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

// Delete dead ends. Vertices with the same head and the same two children
// have identical labelled suffix languages, by induction from the last layer.
Graph reduce(const Graph &f) {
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
        require(!a[t].empty(), "no six-column path");
        tags.swap(y);
    }
    return a;
}

struct State {
    U i, a, b;
    bool operator==(State const &) const = default;
};
struct Hash {
    L operator()(State t) const {
        return (L(t.a) * 854433843824357ull + t.b) * 795392093ull + t.i;
    }
};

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
    static_assert(sizeof(W) == block + 1);
    for (int g = 0; g < 2; g++)
        for (int a = 0; a < (g ? 22 : 4); a++)
            table[g][a].init(g ? 10 : 1, a);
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
