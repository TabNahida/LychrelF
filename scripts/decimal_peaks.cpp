// Nine opposite sums at a fixed cut, for the variable-depth theorem.
// Search backwards from the terminal rows. Ordinary and growing steps
// use different high divisors. The low side always advances by one digit.
#include <algorithm>
#include <array>
#include <cstdint>
#include <deque>
#include <iostream>
#include <limits>
#include <stdexcept>
#include <unordered_map>
#include <vector>
using namespace std;
namespace {
using Key = uint64_t;
using Id = uint32_t;
constexpr int span = 9;
constexpr Key power(int k) {
    Key x = 1;
    while (k-- > 0)
        x *= 19;
    return x;
}
constexpr Key radix = power(span);
void check(bool ok, const char *reason) {
    if (!ok)
        throw runtime_error(reason);
}
struct Frame {
    int a, c, q;
};
array<Frame, 36> reference;
struct Letter {
    int q, a, c;
};
struct Column {
    vector<Letter> from[19];
};
struct Columns {
    Column next[11][2];
    explicit Columns(int scale) {
        for (int a = -1; a < scale; a++)
            for (int c = 0; c < 2; c++)
                for (int q = 0; q <= 18; q++) {
                    int high = q + 10 * a, low = q + c;
                    for (int y = 0; y < 10; y++) {
                        int ar = high - scale * y;
                        if (ar >= -1 && ar < scale)
                            next[a + 1][c].from[y + low % 10].push_back({q, ar, low / 10});
                    }
                }
    }
    template <class Fn> void pred(int a, int c, Key out, Key in, Key unit, Fn &fn) const {
        if (unit == radix) {
            fn(in);
            return;
        }
        for (auto [q, b, h] : next[a + 1][c].from[out % 19])
            pred(b, h, out / 19, in + unit * q, unit * 19, fn);
    }
};
int shift(int phase, int amount) { return (phase + 36 + 4 * amount) % 36; }
Key reference_word(int phase) {
    Key r = 0;
    for (int j = span - 1; j >= 0; j--)
        r = r * 19 + reference[shift(phase, j)].q;
    return phase * radix + r;
}

struct Graph {
    Columns normal{1}, grow{10};
    vector<Key> rows;
    unordered_map<Key, Id> index;
    vector<Id> first{0}, from;
    Id insert(Key x) {
        auto [it, add] = index.emplace(x, Id(index.size()));
        if (add)
            rows.push_back(x);
        return it->second;
    }
    void close() {
        for (size_t j = first.size() - 1; j < rows.size(); j++) {
            auto z = rows[j];
            int k = int(z / radix);
            bool inc = k % 4 == 0;
            int prev = inc ? shift(k, -3) + 3 : k - 1;
            auto [a, b, q] = reference[prev];
            auto visit = [&](Key s) { from.push_back(insert(prev * radix + s)); };
            (inc ? grow : normal).pred(a, b, z % radix, 0, 1, visit);
            check(max(rows.size(), from.size()) < numeric_limits<Id>::max(), "graph capacity");
            first.push_back(Id(from.size()));
        }
        cout << "B " << rows.size() << " " << from.size() << '\n';
    }
    void potentials() const {
        // f permits a time step at the current depth. g first has to
        // move the cut inwards. At a time step just before a move,
        // the current sum must disagree with the reference.
        constexpr int bottom = -100;
        struct Label {
            int f = bottom, g = bottom;
            bool queued = false;
        };
        const size_t n = rows.size();
        vector<Label> cost(n);
        vector<Id> outer(n);
        vector<bool> bad(n);
        deque<Id> q;
        auto raise = [&](Id v, int price, bool must) {
            auto &t = cost[v];
            int &old = must ? t.g : t.f;
            if (old >= price)
                return;
            check(price <= 100, "unbounded cost");
            old = price;
            if (!t.queued) {
                q.push_back(v);
                t.queued = true;
            }
        };
        for (Id v = 0; v < n; v++) {
            Key x = rows[v];
            int s = x / radix;
            bad[v] = int(x % radix % 19) != reference[s].q;
            int t = shift(s, -1);
            Key out = (x % radix * 19) % radix + reference[t].q;
            outer[v] = index.at(t * radix + out);
            if (bad[v])
                raise(v, 0, false);
        }
        while (!q.empty()) {
            Id w = q.front();
            q.pop_front();
            auto &z = cost[w];
            z.queued = false;
            int add = rows[w] / radix % 4 == 0 ? 3 : 0;
            for (Id j = first[w]; j < first[w + 1]; j++) {
                Id v = from[j];
                int target = bad[v] ? max(z.f, z.g) : z.f;
                if (target != bottom)
                    raise(v, target + add, false);
            }
            raise(outer[w], max(z.f, z.g) - 1, true);
        }
        // A missing value denotes an impossible continuation. Check the
        // inequalities on the stored arcs after all queue updates.
        int upper = bottom, initial = bottom;
        Id finite = 0;
        for (Id w = 0; w < n; w++) {
            auto [f, g, unused] = cost[w];
            int best = max(f, g), t = rows[w] / radix;
            upper = max(upper, best);
            finite += best != bottom;
            if (!bad[w] && int(rows[w] % radix / 19 % 19) == reference[shift(t, 1)].q)
                initial = max(initial, best);
            if (bad[w])
                check(f >= 0, "bad reference sum");
            if (best != bottom)
                check(best > bottom + 1 && cost[outer[w]].g >= best - 1, "cost of moving");
            for (Id j = first[w]; j < first[w + 1]; j++) {
                Id v = from[j];
                int val = bad[v] ? best : f;
                if (val != bottom)
                    check(cost[v].f >= val + (t % 4 == 0 ? 3 : 0), "cost of time");
            }
        }
        cout << "P " << finite << " " << upper << " " << initial << '\n';
    }
};
// At the first term of width 2b+2 retain b-10 pairs. The twenty-two
// middle digits have the nine sums in the graph and two free sums.
// Stop a trial on the first repeated vector or a failed exterior.
struct Middle {
    static constexpr int limit = 160;
    array<Key, limit> failed{}, success{};
    int follow(int d, Key word, int center) const {
        int m = 22, t = d * 4;
        array<int, 22 + limit / 4> x{}, y{};
        for (int j = 0; j < 11; j++) {
            int v = j < 9 ? int(word % 19) : (j == 9 ? center % 19 : center / 19);
            x[j] = min(v, 9);
            x[21 - j] = v - x[j];
            word /= 19;
        }
        Key last[12]{};
        for (int i = 0; i < limit; i++) {
            Key curr = 0;
            for (int j = 9; j >= 0; j--)
                curr = curr * 19 + x[j] + x[m - 1 - j];
            if (i >= 12 && last[i % 12] == curr)
                return i;
            last[i % 12] = curr;
            auto [a, c, q] = reference[t];
            for (int j = 0; j < m; j++) {
                c += x[j] + x[m - 1 - j];
                y[j] = c % 10;
                c /= 10;
            }
            if (t % 4 == 3) {
                if (c + a < 0 || c + a >= 10)
                    return -i - 1;
                y[m++] = c + a;
                t = shift(t - 3, 3);
            } else {
                if (c + a)
                    return -i - 1;
                ++t;
            }
            copy_n(y.begin(), m, x.begin());
        }
        throw runtime_error("increase the time guard");
    }
    void compute(const vector<Key> &rows) {
        Key starts = 0;
        for (auto x : rows)
            if (x / radix % 4 == 0) {
                int d = x / radix / 4;
                ++starts;
                for (int v = 0; v < 361; v++) {
                    int i = follow(d, x % radix, v);
                    if (i >= 0) {
                        success[i]++;
                        cout << "F " << d << " " << x % radix << " " << v << " " << i << "\n";
                    } else
                        failed[-1 - i]++;
                }
            }
        cout << "T " << starts << " " << 361 * starts << "\n";
        for (int i = 0; i < limit; i++)
            if (success[i] + failed[i])
                cout << "D " << i << " " << failed[i] << " " << success[i] << "\n";
    }
};
} // namespace
int main() try {
    for (int i = 0; i < 36; i++) {
        auto &[a, c, q] = reference[i];
        check(bool(cin >> a >> c >> q) && a >= -1 && a < (i % 4 == 3 ? 10 : 1) && c >= 0 &&
                  c <= 1 && q >= 0 && q <= 18,
              "reference");
    }
    vector<Key> targets;
    int d, i;
    Key code;
    while (cin >> d) {
        check(bool(cin >> i >> code) && d >= 0 && d < 9 && i >= 0 && i < 4 && code < radix,
              "target");
        targets.push_back((4 * d + i) * radix + code);
    }
    check(cin.eof() && !targets.empty(), "input");
    Graph g;
    for (int k = 0; k < 36; k++)
        g.insert(reference_word(k));
    g.close();
    g.potentials();
    for (auto x : targets)
        check(g.index.contains(x), "uncovered terminal row");

    cout.flush();
    Middle{}.compute(g.rows);
    cout.flush();
    check(bool(cout), "write");
} catch (const exception &e) {
    cerr << e.what() << endl;
    return 1;
}
