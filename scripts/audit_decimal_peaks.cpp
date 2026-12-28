// Independently lift the time graph from zero to nine sums. Retain one
// new digit at each vertex if some continuation reaches a terminal row.
// Evaluate the inequalities by simultaneous relaxation, without the
// primary solver's predecessor recursion or work queue for costs.
#include <algorithm>
#include <array>
#include <bit>
#include <cstdint>
#include <iostream>
#include <stdexcept>
#include <unordered_map>
#include <vector>
#include <string>
using namespace std;
namespace {
using U = uint32_t;
using Key = uint64_t;
constexpr Key base = 322687697779ULL;
static_assert(base == 19ULL * 19 * 19 * 19 * 19 * 19 * 19 * 19 * 19);
struct Ref {
    int a, b, sum;
};
Ref table[36];
void need(bool yes) {
    if (!yes)
        throw runtime_error("invalid peak calculation");
}
struct Rule {
    U x, y, letter;
};
U letter(int scale, int a, int b) { return (scale == 1 ? 0 : 4) + 2 * (a + 1) + b; }
struct Alphabet {
    vector<Rule> rules[26];
    U from[26][19]{};
    Alphabet() {
        for (int scale : {1, 10})
            for (int a = -1; a < scale; a++)
                for (int b = 0; b <= 1; b++) {
                    int u = letter(scale, a, b);
                    for (int x = 0; x < 19; x++)
                        for (int bit = 0; bit <= 1; bit++) {
                            int hi = 10 * a + x + bit;
                            if (hi < 0 || hi >= 10 * scale)
                                continue;
                            int y = hi / scale, lo = x + b;
                            int r = y + lo % 10;
                            int after = hi % scale - bit;
                            // Either entering carry may give the same output.
                            U z = 1u << x;
                            if (from[u][r] & z)
                                continue;
                            from[u][r] |= z;
                            rules[u].push_back({z, 1u << r, letter(scale, after, lo / 10)});
                        }
                }
    }
    U pre(U u, U bits) const {
        U val = 0;
        while (bits) {
            val |= from[u][countr_zero(bits)];
            bits &= bits - 1;
        }
        return val;
    }
};
struct Arc {
    U u, v, letter;
};
struct Rows {
    vector<Key> keys;
    vector<Arc> arcs;
    void init() {
        for (U i = 0; i < 36; i++) {
            keys.push_back(i * base);
            auto [a, b, sum] = table[i];
            bool h = i % 4 == 3;
            arcs.push_back({i, h ? (i + 9) % 36 : i + 1, letter(h ? 10 : 1, a, b)});
        }
    }
    void lift(const Alphabet &alphabet, const vector<Key> &goals, Key unit) {
        U n = keys.size();
        vector<U> masks(n), ahead(n), start(n + 1), pending;
        vector<bool> queued(n);
        for (auto e : arcs)
            ++start[e.v + 1];
        for (U i = 1; i <= n; i++)
            start[i] += start[i - 1];
        vector<U> place = start;
        vector<pair<U, U>> back(arcs.size());
        for (auto e : arcs)
            back[place[e.v]++] = {e.u, e.letter};
        auto allow = [&](U i, U more) {
            if (!(more & ~masks[i]))
                return;
            masks[i] |= more;
            if (!queued[i]) {
                queued[i] = true;
                pending.push_back(i);
            }
        };
        // Only the prefixes of the requested rows need a hash table.
        unordered_map<Key, U> goal;
        for (auto k : goals) {
            auto word = k % base;
            goal[k - word + word % unit] |= 1u << (word / unit % 19);
        }
        for (U i = 0; i < n; i++) {
            auto it = goal.find(keys[i]);
            if (it != goal.end()) {
                allow(i, it->second);
                goal.erase(it);
            }
        }
        need(goal.empty());
        while (!pending.empty()) {
            auto v = pending.back();
            pending.pop_back();
            queued[v] = false;
            for (U j = start[v]; j < start[v + 1]; j++) {
                auto [u, a] = back[j];
                allow(u, alphabet.pre(a, masks[v]));
            }
        }
        Rows out;
        for (U i = 0; i < n; i++) {
            ahead[i] = out.keys.size();
            for (U b = masks[i]; b; b &= b - 1)
                out.keys.push_back(keys[i] + unit * countr_zero(b));
        }
        need(out.keys.size() < 50000000);
        out.arcs.reserve(out.keys.size() * 3 / 2);
        for (auto [u, v, k] : arcs)
            for (auto [x, y, a] : alphabet.rules[k])
                if ((masks[u] & x) && (masks[v] & y))
                    out.arcs.push_back({ahead[u] + popcount(masks[u] & (x - 1)),
                                        ahead[v] + popcount(masks[v] & (y - 1)), a});
        keys.swap(out.keys);
        arcs.swap(out.arcs);
    }
    void build(const Alphabet &alphabet, const vector<Key> &goals) {
        init();
        for (Key unit = 1; unit < base; unit *= 19)
            lift(alphabet, goals, unit);
        cout << "B " << keys.size() << " " << arcs.size() << '\n';
    }
    void labels(const vector<Key> &required) const {
        const int missing = -999;
        const U n = keys.size();
        vector<int> f(n, missing), g(n, missing);
        vector<bool> bad(n);
        vector<U> predecessor(n);
        {
            unordered_map<Key, U> id;
            id.reserve(n);
            for (U i = 0; i < n; i++)
                need(id.emplace(keys[i], i).second);
            for (Key h : required)
                need(id.contains(h));
            for (U i = 0; i < n; i++) {
                Key k = keys[i] % base;
                U r = keys[i] / base, h = (r + 32) % 36;
                if (int(k % 19) != table[r].sum) {
                    f[i] = 0;
                    bad[i] = true;
                }
                predecessor[i] = id.at(h * base + k * 19 % base + table[h].sum);
            }
        }
        for (int t = 0;; t++) {
            need(t < 200);
            bool changed = false;
            auto update = [&](int &dest, int v) {
                if (v > dest) {
                    changed = true;
                    dest = v;
                }
            };
            for (auto [v, w, u] : arcs) {
                int best = bad[v] ? max(f[w], g[w]) : f[w];
                if (best != missing)
                    update(f[v], best + 3 * (u >= 4));
            }
            for (U i = 0; i < n; i++)
                if (max(f[i], g[i]) != missing)
                    update(g[predecessor[i]], max(f[i], g[i]) - 1);
            if (!changed)
                break;
        }
        U count = 0;
        int high = missing, initial = missing;
        for (U i = 0; i < n; i++) {
            int v = max(f[i], g[i]);
            if (v == missing)
                continue;
            ++count;
            high = max(high, v);
            if (!bad[i] && int(keys[i] % base / 19 % 19) == table[(keys[i] / base + 4) % 36].sum)
                initial = max(initial, v);
        }
        cout << "P " << count << " " << high << " " << initial << '\n';
    }
};

struct Middle {
    using Big = __int128_t;
    array<int, 10000> rev{};
    array<Big, 37> ten{1};
    Middle() {
        for (int j = 1; j < 10000; j++)
            rev[j] = rev[j / 10] / 10 + (j % 10) * 1000;
        for (size_t i = 1; i < ten.size(); i++)
            ten[i] = ten[i - 1] * 10;
    }
    Key code(Big x, int width) const {
        Key l = x % ten[10], h = x / ten[width - 10];
        Key k = 0;
        for (Key t = 1000000000; t; t /= 10, h /= 10)
            k = 19 * k + (h % 10 + l / t % 10);
        return k;
    }
    Big reverse(Big x, int width) const {
        Big y = 0;
        for (; width >= 4; width -= 4, x /= 10000)
            y = 10000 * y + rev[x % 10000];
        for (; width; width--, x /= 10)
            y = 10 * y + x % 10;
        return y;
    }
    // The final few long paths need more than signed 128-bit precision.
    int finish(int t, Big x, int width, int i, Key past[]) const {
        string s(width, '0');
        for (int j = width; j-- > 0; x /= 10)
            s[j] += int(x % 10);
        for (; i < 185; i++) {
            Key k = 0;
            for (int j = 10; j-- > 0;)
                k = k * 19 + s[j] + s[width - j - 1] - 2 * '0';
            if (past[i % 12] == k)
                return i;
            past[i % 12] = k;
            string out(width, '0');
            int h = table[t].b;
            for (int j = width; j-- > 0;) {
                h += s[j] + s[width - j - 1] - 2 * '0';
                out[j] += h % 10;
                h /= 10;
            }
            h += table[t].a;
            bool grow = t % 4 == 3;
            if (h < 0 || h >= (grow ? 10 : 1))
                return -1 - i;
            if (grow) {
                out.insert(out.begin(), char('0' + h));
                width++;
            }
            t = (t + (grow ? 9 : 1)) % 36;
            s.swap(out);
        }
        throw runtime_error("increase audit guard");
    }
    int last(int t, Key initial, Big sum) const {
        Key past[12]{initial};
        int w = 22;
        for (int i = 1;; i++) {
            Big y = sum + table[t].a * ten[w] + table[t].b;
            if (t % 4 == 3) {
                ++w;
                t = (t + 9) % 36;
            } else
                ++t;
            if (y < 0 || y >= ten[w])
                return -i;
            if (w == 35)
                return finish(t, y, w, i, past);
            Key k = code(y, w);
            if (i >= 12 && past[i % 12] == k)
                return i;
            past[i % 12] = k;
            sum = y + reverse(y, w);
        }
    }
    void scan(const vector<Key> &states) const {
        Key trials = 0;
        array<Key, 186> pass{}, fail{};
        for (auto x : states) {
            int t = x / base;
            if (t % 4)
                continue;
            auto code = x % base;
            Big sum = 0;
            auto w = code;
            for (int j = 0; j < 9; j++, w /= 19)
                sum += (w % 19) * (ten[j] + ten[21 - j]);
            for (int q = 0; q < 361; q++) {
                ++trials;
                int i = last(t, code + (q % 19) * base,
                             sum + (q % 19) * (ten[9] + ten[12]) + (q / 19) * (ten[10] + ten[11]));
                if (i < 0)
                    ++fail[-1 - i];
                else {
                    ++pass[i];
                    cout << "F " << t / 4 << " " << code << " " << q << " " << i << "\n";
                }
            }
        }
        cout << "T " << trials / 361 << " " << trials << "\n";
        for (size_t i = 0; i < pass.size(); i++)
            if (pass[i] + fail[i])
                cout << "D " << i << " " << fail[i] << " " << pass[i] << "\n";
    }
};

// Recheck the shortened comparisons from full strings in ordinary
// decimal arithmetic. The initial outer sums prescribe the image, so
// the first literal comparison may also use the splits of that image.
void short_inputs() {
    string x;
    int d, r;
    while (cin >> d >> r >> x) {
        need(71 <= d && d <= 73 && 2 * d <= int(x.size()) && x.size() <= 160 && 2 <= r && r <= 12 &&
             x[0] != '0' && x.find_first_not_of("0123456789") == string::npos);
        for (int i = 0; i < r; i++) {
            string old = x;
            for (int t = 0; t < 12; t++) {
                string y = x;
                int carry = 0;
                for (size_t j = 0; j < x.size(); j++) {
                    carry += x[j] + x[x.size() - 1 - j] - 2 * '0';
                    y[x.size() - 1 - j] = char('0' + carry % 10);
                    carry /= 10;
                }
                if (carry)
                    y.insert(y.begin(), '1');
                x.swap(y);
            }
            need(x.size() == old.size() + 3);
            int a = 0, b = 0, m = int(old.size() / 2);
            while (a < m && old[a] + old[old.size() - 1 - a] == x[a] + x[x.size() - 1 - a])
                ++a;
            while (b < m && old[b] == x[b] && old[old.size() - 1 - b] == x[x.size() - 1 - b])
                ++b;
            need(a >= d);
            if (i)
                cout << " ";
            cout << a - d << " " << (i ? max(-1, b - d) : a - d);
        }
        cout << "\n";
    }
    need(cin.eof());
}
} // namespace
int main(int argc, char **argv) try {
    if (argc == 2 && string(argv[1]) == "--short") {
        short_inputs();
        cout.flush();
        need(bool(cout));
        return 0;
    }
    need(argc == 1);
    for (int j = 0; j < 36; j++) {
        auto &[a, b, q] = table[j];
        need(bool(cin >> a >> b >> q) && a >= -1 && a < (j % 4 == 3 ? 10 : 1) && b >= 0 && b <= 1 &&
             q >= 0 && q < 19);
    }
    vector<Key> goals;
    int d, t;
    Key code;
    while (cin >> d) {
        need(bool(cin >> t >> code) && d >= 0 && d < 9 && t >= 0 && t < 4 && code < base);
        Key word = (4 * d + t) * base + code;
        goals.push_back(word);
    }
    need(cin.eof() && !goals.empty());
    Alphabet alphabet;
    Rows all;
    all.build(alphabet, goals);
    all.labels(goals);
    cout.flush();
    Middle{}.scan(all.keys);
    cout.flush();
    need(bool(cout));
} catch (const exception &e) {
    cerr << e.what() << endl;
    return 1;
}
