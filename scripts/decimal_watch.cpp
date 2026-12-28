// Finite windows of decimal pair sums, with an unrestricted center.
// Visit times in both orders. A surviving partial path is only a necessary
// condition. Prefix entries keep their parents for exact-width testing.
#include "exterior_middle.hpp"
#include <limits>
#include <tuple>
namespace {
using namespace middle;
constexpr int period = 11;
constexpr int maxTimeIndex = 60; // Only limits the choice of a test position.
constexpr int widthLimit = 128;

struct Relation {
    vector<Arc> arc[26][19];
    Mask pre[26][19]{}, dest[26][19]{};
    int offset[26]{};
    void link(int u, int x, int y, int edge) {
        arc[u][x].push_back({y, char(edge)});
        pre[u][y] |= 1u << x;
        dest[u][x] |= 1u << y;
    }
    explicit Relation(bool reverse) {
        if (!reverse) {
            Automaton a;
            for (int u = 0; u < 26; u++) {
                offset[u] = a.offset[u];
                for (int x = 0; x < 19; x++)
                    for (auto [y, v] : a.arc[u][x])
                        link(u, x, y, v);
            }
            return;
        }
        // Inverse calculation. Split a prospective output into two
        // digits. The low carries determine the old pair sum.
        for (int u = 0; u < 26; u++) {
            int factor = u < 4 ? 1 : 10;
            int a = offset[u] = u < 4 ? -(u / 2) : (u - 4) / 2 - 1;
            for (int h = 0; h < 10; h++)
                for (int l = 0; l < 10; l++)
                    for (int c = 0; c <= 1; c++) {
                        int q = 10 * c + l - (u & 1), v = q + 10 * a - factor * h;
                        if (0 <= q && q <= 18 && v >= -1 && v < factor)
                            link(u, h + l, q, (factor == 1 ? -2 * v : 6 + 2 * v) + c);
                    }
        }
    }
};

struct Plan {
    long long cost = numeric_limits<long long>::max(), total = 0;
    int at = -1, depth = 0;
};
struct Link {
    int vertex, cut;
};
struct Row {
    vector<Link> out;
    vector<int> first;
    int size() const { return int(first.size()) - 1; }
};
struct Window {
    const Relation &rel;
    int T, left = 0, right;
    bool reverse;
    vector<Row> layers;
    vector<vector<vector<int>>> parent;
    int time(int i) const { return reverse ? T - i : i; }
    Window(const Relation &rel, const vector<string> &words, int rounds, bool reverse)
        : rel(rel), T(rounds * period), right(T), reverse(reverse), layers(T + 1),
          parent(maxTimeIndex + 1) {
        int m = words.size();
        for (int i = 0; i <= T; i++) {
            Row &row = layers[i];
            row.first.push_back(0);
            for (int j = 0; j < m; j++) {
                if (i < T) {
                    int t = min(time(i), time(i + 1)) % period;
                    // Between complete rounds the cut can change, but it
                    // must still describe the same observed outer sums.
                    if (t + 1 == period) {
                        for (int k = 0; k < m; k++)
                            row.out.push_back({k, words[reverse ? k : j][t]});
                    } else
                        row.out.push_back({j, words[j][t]});
                }
                row.first.push_back(int(row.out.size()));
            }
        }
    }
    // Expand one open pair. On this time interval compute suffix
    // reachability first, then intersect it with prefix reachability.
    void grow(int cap) {
        vector<vector<Mask>> allowed(right + 1);
        allowed[right].assign(layers[right].size(), sums);
        for (int i = right; i-- > left;) {
            auto &row = layers[i];
            auto &a = allowed[i];
            a.resize(row.size());
            for (int x = 0; x < row.size(); x++) {
                for (int j = row.first[x]; j < row.first[x + 1]; j++) {
                    auto [y, u] = row.out[j];
                    a[x] |= Automaton::step(rel.pre[u], allowed[i + 1][y]);
                }
            }
        }
        vector<int> n(right + 1);
        for (int i = left; i <= right; i++) {
            auto &r = layers[i];
            auto &a = allowed[i];
            if (i < right) {
                vector<Mask> c(layers[i + 1].size());
                for (int x = 0; x < r.size(); x++)
                    if (a[x])
                        for (int j = r.first[x]; j < r.first[x + 1]; j++) {
                            auto [y, u] = r.out[j];
                            c[y] |= Automaton::step(rel.dest[u], a[x]);
                        }
                for (int j = 0; j < (int)c.size(); j++)
                    allowed[i + 1][j] &= c[j];
            }
            for (Mask v : a)
                n[i] += popcount(v);
            require(n[i] > 0, "unexpected empty window");
        }
        // The cap may shorten the interval. It never drops individual
        // choices at a retained time. Break ties by original time.
        int l = left, r = left - 1;
        for (int i = left; i <= right;) {
            if (n[i] > cap) {
                ++i;
                continue;
            }
            int j = i;
            while (j <= right && n[j] <= cap)
                j++;
            if (j - i > r - l + 1 || (reverse && j - i == r - l + 1))
                l = i, r = j - 1;
            i = j;
        }
        require(l < r, "window too small, no conclusion");
        for (int i = left; i < l; i++)
            layers[i] = {};
        for (int i = r + 1; i <= right; i++)
            layers[i] = {};
        left = l;
        right = r;
        for (int i = l; i <= r; i++) {
            Row next;
            auto &row = layers[i];
            auto &a = allowed[i];
            int t = time(i);
            if (t <= maxTimeIndex) {
                parent[t].emplace_back();
                parent[t].back().reserve(n[i]);
            }
            next.first.reserve(n[i] + 1);
            next.first.push_back(0);
            vector<int> ids;
            if (i < r) {
                ids.reserve(allowed[i + 1].size() + 1);
                ids.push_back(0);
                for (auto m : allowed[i + 1])
                    ids.push_back(ids.back() + popcount(m));
                next.out.reserve(n[i] + n[i] / 2);
            }
            for (int x = 0; x < row.size(); x++)
                for (Mask w = a[x]; w; w &= w - 1) {
                    int q = countr_zero(w);
                    if (t <= maxTimeIndex)
                        parent[t].back().push_back(19 * x + q);
                    if (i < r)
                        for (int j = row.first[x]; j < row.first[x + 1]; j++) {
                            auto [y, u] = row.out[j];
                            Mask keep = allowed[i + 1][y];
                            for (auto [s, c] : rel.arc[u][q])
                                if ((keep >> s) & 1)
                                    next.out.push_back(
                                        {ids[y] + popcount(keep & ((1u << s) - 1)), c});
                        }
                    next.first.push_back(int(next.out.size()));
                }
            require(next.size() == n[i], "row size");
            row = move(next);
        }
    }

    // For each initial width choose an economical observation time and
    // prefix length. Include every assignment of the unobserved pairs.
    void plan(const vector<int> &gain, vector<Plan> &p, int depth) {
        for (int k = left; k <= right; k++) {
            int t = time(k);
            if (t > maxTimeIndex)
                continue;
            long long work = layers[k].size();
            for (int extra = 0; extra <= 12; extra += 2, work *= 19) {
                for (int odd = 0; odd < 2; odd++) {
                    int m = 2 * depth + extra + odd - gain[t];
                    if (m < 0 || m >= int(p.size()))
                        continue;
                    long long total = work * (odd ? 10 : 1), cost = total * (1 + t / 5);
                    if (cost < p[m].cost || (cost == p[m].cost && t < p[m].at))
                        p[m] = {cost, total, t, depth};
                }
            }
        }
        long long count = 0;
        for (int i = left; i <= right; i++)
            count += layers[i].size();
        cout << "L " << depth << " " << min(time(left), time(right)) << " "
             << max(time(left), time(right)) << " " << count << "\n";
    }
};

using Word = array<uint8_t, widthLimit>;
struct Search {
    const Relation &rel;
    bool reverse;
    int rounds, depth, cap, high;
    vector<string> words;
    vector<int> gain;

    Search(const Relation &rel, bool reverse, int R, int K, int C, int M)
        : rel(rel), reverse(reverse), rounds(R), depth(K), cap(C), high(M), gain{0} {
        require(R >= 1 && R <= 18 && K >= 1 && K <= 32 && C >= 100 && C <= 6000000 && M >= 0 &&
                    M <= 50,
                "range");
    }
    void read(int n) {
        require(n >= 1 && n <= 8, "variants");
        string same;
        for (int j = 0; j < n; j++) {
            string s, w;
            require(cin >> s >> w && s.size() == period && w.size() == period && (!j || s == same),
                    "growth");
            same = s;
            for (int k = 0; k < period; k++) {
                int e = s[k] - '0', q = w[k] - 'a';
                require((e == 0 || e == 1) && q >= 0 && q < (e ? 22 : 4), "symbol");
                w[k] = char(q + 4 * e);
            }
            words.push_back(w);
        }
        for (int t = 0; t < period * rounds; t++)
            gain.push_back(gain.back() + int(same[t % period] - '0'));
        require(high + gain.back() < widthLimit, "width");
    }

    // First implementation: materialize every digit of the image
    // from low to high before folding it into pair sums.
    bool direct(Word &v, int n, int u) const {
        Word b;
        int c = u & 1;
        for (int i = 0; i < n; i++) {
            int x = v[min(i, n - i - 1)] + c;
            c = x >= 10;
            b[i] = x - 10 * c;
        }
        int h = rel.offset[u] + c;
        if (h < 0 || h > 9 || (u < 4 && h))
            return false;
        if (u >= 4)
            b[n++] = h;
        for (int i = 0; 2 * i < n; i++)
            v[i] = b[i] + b[n - 1 - i];
        return true;
    }
    // Second implementation: expose the low half and a possible
    // center, then fold in the high digits with the growth shift.
    bool half(Word &v, int n, int u) const {
        int c = u % 2, e = u >= 4, k = n / 2;
        Word b;
        b[k] = 0;
        for (int j = 0; j < (n + 1) / 2; j++) {
            int s = v[j] + c;
            b[j] = s % 10;
            c = s / 10;
        }
        for (int j = k; j-- > 0;) {
            int s = v[j] + c;
            b[j + e] += s % 10;
            c = s / 10;
        }
        int leading = rel.offset[u] + c;
        if (leading < 0 || leading >= (e ? 10 : 1))
            return false;
        if (e)
            b[0] += leading;
        if ((n + e) % 2)
            b[k] *= 2;
        copy_n(b.begin(), (n + e + 1) / 2, v.begin());
        return true;
    }
    bool accepts(int t, int j, int n, const Word &initial) const {
        Word v;
        copy_n(initial.begin(), (n + 1) / 2, v.begin());
        while (t < period * rounds) {
            int u = words[j][t % period];
            if (!(reverse ? half(v, n, u) : direct(v, n, u)))
                return false;
            n += u >= 4;
            t++;
            if (t % period == 0 && t < period * rounds) {
                for (int h = 0; h < int(words.size()); h++)
                    if (accepts(t, h, n, v))
                        return true;
                return false;
            }
        }
        return true;
    }
    void run() {
        Window window(rel, words, rounds, reverse);
        vector<Plan> plans(high + 1);
        window.plan(gain, plans, 0);
        for (int k = 1; k <= depth; k++) {
            window.grow(cap);
            window.plan(gain, plans, k);
        }
        for (int m = 0; m <= high; m++) {
            auto [cost, total, t, k] = plans[m];
            require(t >= 0 && total > 0 && total <= 12000000, "test size, no conclusion");
            int n = m + gain[t];
            long long checked = 0, hits = 0;
            int count = k ? int(window.parent[t][k - 1].size()) : int(words.size());
            for (int index = 0; index < count; index++) {
                int j = index;
                Word q;
                for (int h = k; h-- > 0;) {
                    int v = window.parent[t][h][j];
                    q[h] = v % 19;
                    j = v / 19;
                }
                auto generate = [&](auto &&self, int h) -> void {
                    if (2 * h >= n) {
                        ++checked;
                        if (accepts(t, j, n, q)) {
                            require(++hits <= 50000, "output limit, no conclusion");
                            cout << "H " << j << " ";
                            if (!n)
                                cout << "-";
                            for (int i = 0; 2 * i < n; i++)
                                cout << char('a' + q[i]);
                            cout << "\n";
                        }
                        return;
                    }
                    for (int v = 0; v < 19; v += 2 * h + 1 == n ? 2 : 1) {
                        q[h] = v;
                        self(self, h + 1);
                    }
                };
                generate(generate, k);
            }
            require(checked == total, "trial count");
            cout << "P " << m << " " << t << " " << k << " " << count << " " << total << " " << hits
                 << endl;
        }
    }
};
} // namespace

int main(int argc, char **argv) try {
    require(argc == 2, "decimal_watch REVERSE");
    int dir = stoi(argv[1]);
    require(dir == 0 || dir == 1, "direction");
    Relation rel(dir);
    int r, k, cap, m, n;
    while (cin >> r) {
        require(bool(cin >> k >> cap >> m >> n), "batch");
        Search s(rel, dir, r, k, cap, m);
        s.read(n);
        s.run();
    }
    require(cin.eof(), "unexpected input");
} catch (const exception &e) {
    cerr << e.what() << '\n';
    return 1;
}
