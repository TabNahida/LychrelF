// Long decimal prefixes with eight-step exterior data. Read the
// exterior graph backwards, from the last known pair towards the ends.
// No state identification by hashes, no floating point arithmetic.
#include <algorithm>
#include <array>
#include <compare>
#include <cstdint>
#include <iostream>
#include <map>
#include <stdexcept>
#include <unordered_map>
#include <utility>
#include <string>
#include <vector>

namespace {
using namespace std;
using E = pair<int, int>;
void check(bool b, const char *message) {
    if (!b)
        throw runtime_error(message);
}
constexpr int inf = 1000000000;

struct Graph {
    int n = 0, s = 0;
    vector<int> end, cut;
    vector<vector<E>> to;
    // Exact distance for the base of the induction. Infinity means
    // that this vertex cannot be reached at that depth.
    void step(vector<int> &a, vector<int> &b) const {
        fill(b.begin(), b.end(), inf);
        for (int i = 0; i < n; i++)
            if (a[i] < inf)
                for (auto [v, w] : to[i])
                    b[v] = min(b[v], a[i] + w);
        a.swap(b);
    }
    int terminal(const vector<int> &a) const {
        int m = inf;
        for (int v : end)
            m = min(m, a[v]);
        check(m < inf, "no complete paths");
        return m - 1;
    }
    // One minimizing path at depth 200. Store only every 20th distance
    // vector and reconstruct a block at a time, including the phase chosen
    // at the inner boundary. The Python verifier replays this path forwards.
    void example(vector<int> a) const {
        vector<vector<int>> checkpoints;
        vector<int> b(n);
        for (int t = 0; t < 200; t++) {
            if (t % 20 == 0)
                checkpoints.push_back(a);
            step(a, b);
        }
        int cost = terminal(a), z = -1;
        for (int v : end)
            if (a[v] == cost + 1) {
                z = v;
                break;
            }
        cout << "path " << cost;
        for (int i = 10; i-- > 0;) {
            vector<vector<int>> layer;
            a = move(checkpoints[i]);
            for (int j = 0; j < 20; j++) {
                layer.push_back(a);
                step(a, b);
            }
            for (int j = 20; j-- > 0;) {
                int source = -1;
                for (int v = 0; v < n && source < 0; v++)
                    if (layer[j][v] < inf)
                        for (auto [u, w] : to[v])
                            if (u == z && layer[j][v] + w == a[z]) {
                                source = v;
                                break;
                            }
                check(source >= 0, "missing minimizing path");
                z = source;
                cout << " " << cut[z];
                a.swap(layer[j]);
            }
        }
        check(z >= 0 && z < s, "path origin");
        cout << " " << z % 8 << "\n";
    }
    void verify(int start, int period, int gain) const {
        vector<int> a(n, inf), b(n);
        fill(a.begin(), a.begin() + s, 0);
        example(a);
        vector<int> base;
        vector<vector<int>> price(period, vector<int>(n, inf));
        vector<int> bound(period, inf);
        // A path of length t, with t = period*k + r, will cost
        // at least gain*k + price[r][vertex].
        int settled = 0, depth = 0;
        cout << "prefix";
        for (int t = 1; settled < period; t++) {
            check(t <= 1500, "no finite induction found");
            step(a, b);
            if (t < start) {
                cout << " " << terminal(a);
                continue;
            }
            if (t == start)
                base = a;
            int r = t % period, c = (t / period) * gain;
            bool changed = false;
            for (int v = 0; v < n; v++)
                if (a[v] < inf && a[v] - c < price[r][v]) {
                    price[r][v] = a[v] - c;
                    changed = true;
                }
            bound[r] = min(bound[r], terminal(a) - c);
            settled = changed ? 0 : settled + 1;
            depth = t;
        }
        // Check the induction separately, including the first layer, all
        // transitions out of finite entries and every possible terminal.
        uint64_t cells = 0, arcs = 0;
        for (int j = 0; j < n; j++)
            if (base[j] < inf)
                check(base[j] >= price[start % period][j] + (start / period) * gain,
                      "initial cost");
        for (int r = 0; r < period; r++) {
            for (int j = 0; j < n; j++)
                if (price[r][j] < inf) {
                    ++cells;
                    for (auto [v, w] : to[j]) {
                        check(price[(r + 1) % period][v] + (r + 1 == period ? gain : 0) <=
                                  price[r][j] + w,
                              "transition cost");
                        ++arcs;
                    }
                }
            for (int j : end)
                check(price[r][j] >= bound[r] + 1, "terminal cost");
        }
        cout << "\nprofile " << start << " " << period << " " << gain;
        for (int j : bound)
            cout << " " << j;
        cout << "\ninduction " << depth << " " << cells << " " << arcs << "\n";
        // Equality at all larger depths for this particular test. Restrict
        // to tight edges. A repeated set at the same residue closes the proof.
        vector<int> current;
        for (int j = 0; j < n; j++)
            if (base[j] < inf && base[j] == price[start % period][j] + (start / period) * gain)
                current.push_back(j);
        vector<bool> used(n), terminalVertex(n);
        for (int j : end)
            terminalVertex[j] = true;
        map<pair<int, vector<int>>, int> seen;
        for (int t = start; t <= 1500; t++) {
            int r = t % period;
            bool ok = false;
            for (int j : current)
                if (terminalVertex[j] && price[r][j] == bound[r] + 1)
                    ok = true;
            check(ok, "no tight path");
            if (auto [it, fresh] = seen.emplace(pair{r, current}, t); !fresh) {
                cout << "cycle " << it->second << " " << t - it->second << " " << current.size()
                     << "\n";
                return;
            }
            vector<int> next;
            for (int j : current)
                for (auto [v, w] : to[j])
                    if (!used[v] && price[(r + 1) % period][v] + (r + 1 == period ? gain : 0) ==
                                        price[r][j] + w) {
                        used[v] = true;
                        next.push_back(v);
                    }
            for (int j : next)
                used[j] = false;
            sort(next.begin(), next.end());
            current.swap(next);
        }
        throw runtime_error("no repeated tight set");
    }
};

using U = uint32_t;
using Row = array<pair<int, int>, 8>;
const U bit = 1u << 31;
struct State {
    int width = 0;
    bool waiting = false;
    vector<U> v{0};
    auto operator<=>(const State &) const = default;
    void clean() {
        sort(v.begin(), v.end());
        v.erase(unique(v.begin(), v.end()), v.end());
    }
};
constexpr int K = 4;
struct Step {
    int id;
    bool next, done;
};
uint64_t work = 0;
// A newly lost pair contributes a low digit, and also a high
// digit if the reference does not grow. The tag bit on each word
// temporarily holds the high carry. A nine passes it on unchanged.
void push(State &w, int q, int c, int e) {
    int a = (q + c) % 10;
    int l = min(K, w.width + 1);
    U mask = (U(1) << (5 * l)) - 1;
    for (auto &z : w.v) {
        int h = bool(z & bit);
        z = ((z << 5) + a + (!e) * ((q + h) % 10)) & mask;
        if (q == 9 && h)
            z |= bit;
    }
    w.width = l;
    w.clean();
    w.waiting = q == 9;
}
struct Trans {
    map<State, int> ids;
    vector<const State *> vs;
    unordered_map<uint64_t, Step> memo;
    uint64_t cells = 0, maxset = 0;
    int put(State w) {
        auto [it, add] = ids.emplace(move(w), int(ids.size()));
        if (add) {
            auto &s = it->first;
            vs.push_back(&s);
            cells += s.v.size();
            maxset = max(maxset, uint64_t(s.v.size()));
        }
        return it->second;
    }
    // 'next' advances time, 'done' moves the cut one place out.
    // When both are false the state would be stuck.
    Step generate(State w, int q, int c, int e) {
        if (w.waiting) {
            // Resolve a pending run of nines. After a gain the first
            // low digit of the suffix still needs its shifted high digit.
            if (e)
                for (auto &z : w.v)
                    z += (q + int(bool(z & bit))) % 10;
            if (q == 9 || !e) {
                push(w, q, c, e);
                return {put(move(w)), q != 9, true};
            }
            for (auto &z : w.v)
                z &= ~bit;
            w.clean();
            w.waiting = false;
            return {put(move(w)), true, false};
        }
        // Try both incoming high carries beyond the stored sums.
        // All low carries follow from the known outer pair.
        State out{w.width, false, {}};
        out.v.reserve(2 * w.v.size());
        int poss = 0;
        work += w.v.size();
        for (auto z : w.v) {
            int a[K], b[K], c1 = (q + c) / 10;
            for (int i = 0; i < w.width; i++) {
                a[i] = z & 31;
                z >>= 5;
                b[i] = (a[i] + c1) % 10;
                c1 = (a[i] + c1) / 10;
            }
            for (int t = 0; t < 2; t++) {
                int h = t;
                U v = 0;
                for (int i = w.width - 1; i >= 0; i--) {
                    int d = (a[i] + h) % 10;
                    h = (a[i] + h) / 10;
                    if (i + e < w.width)
                        v = (v << 5) + d + b[i + e];
                }
                if (e && w.width)
                    v = (v << 5) + (q + h) % 10 + b[0];
                out.v.push_back(v | (h ? bit : 0));
                poss |= 1 << h;
            }
        }
        // Ambiguity costs a pair on an ordinary step. With a gain
        // the high side is shifted and a non-nine shields this pair.
        if (poss == 3 && (q == 9 || !e)) {
            push(out, q, c, e);
            return {put(move(out)), q != 9, true};
        }
        for (auto &z : out.v)
            z &= ~bit;
        out.clean();
        return {put(move(out)), true, false};
    }
    Step operator()(int id, int q, int c, int e) {
        uint64_t key = (uint64_t(id) << 8) + 4 * q + c + c + e;
        auto [it, add] = memo.try_emplace(key);
        if (add)
            it->second = generate(*vs[id], q, c, e);
        return it->second;
    }
};
struct Vertex {
    int cut, phase, id;
    auto operator<=>(const Vertex &) const = default;
};
void build(Graph &g) {
    int n, m;
    check(bool(cin >> n >> m) && n > 1 && n <= 25000 && m > 0 && m <= 50000, "invalid graph");
    vector<vector<pair<int, Row>>> in(n);
    for (int i = 0; i < m; i++) {
        int u, v;
        Row row;
        check(bool(cin >> u >> v) && 0 <= u && u < n && 0 < v && v < n, "invalid edge");
        for (auto &[x, y] : row)
            check(bool(cin >> x >> y) && 0 <= x && x <= 18 && (y == 0 || y == 1),
                  "invalid pair or carry");
        in[v].emplace_back(u, row);
    }
    map<Vertex, int> ids;
    vector<Vertex> vs;
    Trans trans;
    trans.put({});
    auto put = [&](Vertex key) {
        auto [it, added] = ids.emplace(key, int(ids.size()));
        if (added) {
            vs.push_back(key);
            if (key.cut == 0)
                g.end.push_back(it->second);
            if (ids.size() > 4000000)
                throw runtime_error("too large");
        }
        return it->second;
    };
    // A finite path may stop at any vertex. Its initial carry
    // from further inside the word is completely unspecified.
    for (int i = 1; i < n; i++)
        for (int j = 0; j < 8; j++)
            put({i, j, 0});
    g.s = vs.size();
    for (int i = 0; i < (int)vs.size(); i++) {
        g.cut.push_back(vs[i].cut);
        auto a = vs[i];
        g.to.emplace_back();
        for (auto &[u, r] : in[a.cut]) {
            int t = 0, y = a.id, j = a.phase;
            for (;;) {
                auto [q, c] = r[j];
                auto [id, next, done] = trans(y, q, c, j % 2);
                y = id;
                j = (j + next) % 8;
                t += next;
                if (done)
                    break;
                if (t > 512)
                    throw runtime_error("local cycle");
            }
            int v = put({u, j, y});
            g.to.back().emplace_back(v, t);
        }
    }
    g.n = vs.size();
    uint64_t arcs = 0;
    for (auto &a : g.to)
        arcs += a.size();
    cout << "graph " << g.n << " " << arcs << " " << g.s << " " << g.end.size() << " "
         << trans.vs.size() << " " << trans.cells << " " << trans.memo.size() << " " << trans.maxset
         << " " << work << "\n";
}

} // namespace
int main() try {
    int start, period, gain;
    check(bool(cin >> start >> period >> gain) && start > 0 && start < 500 && period > 0 &&
              period <= 64 && gain > 0 && gain <= 1000,
          "invalid dimensions");
    Graph g;
    build(g);
    string more;
    check(!(cin >> more) && cin.eof() && !cin.bad(), "trailing data");
    g.verify(start, period, gain);
    cout.flush();
    check(bool(cout), "write failed");
} catch (const exception &e) {
    cerr << e.what() << '\n';
    return 1;
}
