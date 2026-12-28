// For each prescribed outer sum word (one to six pairs), find the first
// positive time attainable by any finite decimal completion.  A lower
// bound and an actual completion must agree or the program fails.
#include <algorithm>
#include <array>
#include <bit>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <map>
#include <random>
#include <memory>
#include <stdexcept>
#include <string>
#include <unordered_set>
#include <utility>
#include <vector>
namespace {
using namespace std;
using U = unsigned int;
const string alphabet = "0123456789ABCDEFGHI";
int K;
constexpr int horizon = 39;
struct Arc {
    int v, u;
    bool same;
};
vector<Arc> edge[26][19];
// The remaining block x of width m (leading zeros retained) changes to
// x+reverse_m(x)+a*10^m+b, and its width increases by e.  The letters
// encode e=0, a=0,-1 or e=1, a=-1,...,9. The low bit is b.
int offset(int u) { return u < 4 ? -(u / 2) : u / 2 - 3; }
int pack(bool e, int a, int b) { return (e ? 6 + 2 * a : -2 * a) + b; }
struct Outer {
    U next;
    int u;
    bool same;
};
// Both choices for the carry into the last prescribed high column.
// h and l are the same sum word weighted in opposite directions.
array<Outer, 2> outer(U id) {
    int n = 1, h = 0, l = 0;
    U w = id;
    for (int j = 0; j < K; j++) {
        int q = w % 19;
        w /= 19;
        h += q * n;
        l = l * 10 + q;
        n *= 10;
    }
    array<Outer, 2> out;
    for (int b = 0; b < 2; b++) {
        bool grow = h + b >= n;
        int d = grow ? 10 : 1;
        int y = (h + b) / d, x = l % n, t = n / 10;
        int u = pack(grow, h - d * y, l / n);
        bool same = true;
        U z = 0;
        for (int j = 0; j < K; j++) {
            int high = y / t, low = x % 10;
            if (high != low)
                same = false;
            z = 19 * z + high + low;
            y %= t;
            x /= 10;
            t /= 10;
        }
        out[b] = {z, u, same};
    }
    return out;
}
// Try the empty center before a single digit.  Even with growth at every
// step, at most 1+horizon decimal digits are needed, including padding.
int center(const string &w) {
    // A center that grows to at most 37 digits fits with its temporary offsets.
    if (w.size() > 36 && count_if(w.begin(), w.end(), [](int c) { return c >= 4; }) > 36)
        throw runtime_error("center too wide for the shortcut");
    for (int j = -1; j < 10; j++) {
        __int128 n = j < 0 ? 1 : 10;
        __int128 a = max(j, 0);
        bool ok = true;
        for (unsigned char u : w) {
            __int128 rev = 0, d = a;
            for (__int128 p = 1; p < n; p *= 10)
                rev = rev * 10 + d % 10, d /= 10;
            __int128 y = a + rev + n * offset(u) + (u & 1);
            if (u >= 4)
                n *= 10;
            if (y < 0 || y >= n) {
                ok = false;
                break;
            }
            a = y;
        }
        if (ok) {
            __int128 rev = 0, d = a;
            for (__int128 p = 1; p < n; p *= 10)
                rev = rev * 10 + d % 10, d /= 10;
            if (rev == a)
                return j;
        }
    }
    return -2;
}
// Peel one more pair. Its input sum q and low carry fix the low
// output digit x. Each possible high digit y gives a residual offset
// v=q+10*a-10^e*y for the interior and a new outer sum x+y.
void setup() {
    for (int u = 0; u < 26; u++) {
        int a = offset(u), b = u & 1;
        int d = u < 4 ? 1 : 10;
        for (int q = 0; q <= 18; q++) {
            int x = (q + b) % 10, c = (q + b) / 10;
            for (int y = 0; y < 10; y++) {
                int v = q + 10 * a - d * y;
                if (v >= -1 && v < d)
                    edge[u][q].push_back({x + y, pack(u >= 4, v, c), x == y});
            }
        }
    }
}
string spelling(U z) {
    string s;
    for (int j = 0; j < K; j++)
        s = alphabet[z % 19] + s, z /= 19;
    return s;
}
// A lookahead set for the next pair: 19 sums, empty, or 10 central
// digits.  Track a superset of all possible remaining centers as we
// assemble a time word.  The last transition must match at both ends.
struct Jump {
    U next[30]{}, chunks[3][1024]{}, pal = 0;
    void init(int u) {
        for (int q = 0; q < 19; q++)
            for (auto e : edge[u][q]) {
                next[q] |= 1u << e.v;
                if (e.same)
                    pal |= 1u << q;
            }
        for (int j = -1; j < 10; j++) {
            int t = j < 0 ? 1 : 10;
            int v = 2 * max(0, j) + offset(u) * t + (u & 1);
            if (u >= 4)
                t *= 10;
            if (v < 0 || v >= t)
                continue;
            int key = t == 1 ? 19 : t == 10 ? v + 20 : v / 10 + v % 10;
            next[j + 20] = 1u << key;
            if (t < 100 || v / 10 == v % 10)
                pal |= 1u << (j + 20);
        }
        for (int i = 0; i < 3; i++)
            for (int j = 1; j < 1024; j++) {
                chunks[i][j] = chunks[i][j & (j - 1)] | next[10 * i + countr_zero((U)j)];
            }
    }
    U operator()(U mask) {
        return chunks[0][mask & 1023] | chunks[1][mask >> 10 & 1023] | chunks[2][mask >> 20];
    }
} jump[26];

using Big = uint64_t;
vector<unsigned char> dist, dist7;
// Certified exclusion by a finite prefix.  state=2 leaves the high carry
// free. Otherwise it fixes that carry to 0 or 1. A growing step may
// impose the two-step constraint proved in docs/decimal-delay.md.
template <class Descend> bool branch(Big z, int k, int n, int state, Descend descend) {
    int q[14], lo[14], hi[15], l = 0;
    hi[0] = 1;
    for (int j = k; j-- > 0;)
        q[j] = z % 19, z /= 19;
    for (int j = 0; j < k; j++)
        lo[j] = (q[j] + l) % 10, l = (q[j] + l) / 10;
    for (int bit = 0; bit <= 1; bit++) {
        if (state != 2 && state != bit)
            continue;
        int c = bit;
        for (int j = k; j-- > 0;)
            hi[j + 1] = (q[j] + c) % 10, c = (q[j] + c) / 10;
        bool same = true;
        Big y = 0;
        for (int j = 0; j < k; j++) {
            int t = hi[j + 1 - c];
            same &= lo[j] == t;
            y = 19 * y + lo[j] + t;
        }
        int flag = c && bit && !l && hi[k] == 0 ? 0 : c && !bit && l && hi[k] == 9 ? 1 : 2;
        if (same || (n > 1 && descend(y, flag)))
            return true;
    }
    return false;
}
bool fits(Big z, int n, int k, Big scale, int state) {
    if (dist[z / scale] > n)
        return false;
    return branch(z, k, n, state, [&](Big y, int flag) { return fits(y, n - 1, k, scale, flag); });
}
// Split on one further initial sum at a time.  Stopping at depth nine
// can only weaken the exclusion. A hit must still have a real witness.
bool possible(Big z, int n, int k, Big scale) {
    if (!fits(z, n, k, scale, 2))
        return false;
    if (k >= 9)
        return true;
    for (int a = 0; a < 19; a++)
        if (possible(19 * z + a, n, k + 1, 19 * scale))
            return true;
    return false;
}
// Extra search for five prescribed pairs. The two carry constraints and
// splitting are necessary conditions only. Always finish with a finite
// witness. Large searches of middle histories are used only if the short
// direct search below fails.
struct Probe {
    static constexpr int last = 14;
    int depth = 12;
    struct Memo {
        Big key = 0;
        uint8_t ruledOut = 0, possible = 255;
    };
    vector<Memo> cache = vector<Memo>(1u << 23);
    Big scale[last + 1]{};
    // Memoize bounds on the first matching step. Values 0 and 1 fix the
    // next high carry. Value 2 permits either. A hash collision is a miss.
    bool match(Big word, int k, int n, int state) {
        if (dist[word / scale[k]] > n)
            return false;
        if (k >= 7 && !dist7.empty() && dist7[word / (scale[k] / 19)] > n)
            return false;
        Big key = (word + 2 * scale[k] * dist.size()) * 3 + state;
        Memo &slot = cache[(key * UINT64_C(0x9e3779b97f4a7c15)) >> (64 - 23)];
        Memo a = slot.key == key ? slot : Memo{key};
        if (a.ruledOut >= n)
            return false;
        if (a.possible <= n)
            return true;
        bool ok =
            branch(word, k, n, state, [&](Big y, int flag) { return match(y, k, n - 1, flag); });
        if (ok)
            a.possible = n;
        else
            a.ruledOut = n;
        slot = a;
        return ok;
    }
    bool live(Big word, int k, int n) {
        if (!match(word, k, n, 2))
            return false;
        if (k == depth)
            return true;
        for (int a = 0; a < 19; a++)
            if (live(19 * word + a, k + 1, n))
                return true;
        return false;
    }

    using Wide = __uint128_t;
    Wide ten[39]{};
    int flip[10000]{};
    Probe() {
        scale[K] = 1;
        for (int j = K + 1; j <= last; j++)
            scale[j] = 19 * scale[j - 1];
        ten[0] = 1;
        for (int j = 1; j <= 38; j++)
            ten[j] = ten[j - 1] * 10;
        for (int j = 0; j < 10000; j++)
            flip[j] = flip[j / 10] / 10 + j % 10 * 1000;
    }
    Wide reverseDigits(Wide v) const {
        Wide y = 0;
        while (v >= 10000) {
            y = 10000 * y + flip[v % 10000];
            v /= 10000;
        }
        if (v >= 1000)
            return y * 10000 + flip[v];
        if (v >= 100)
            return y * 1000 + flip[v] / 10;
        if (v >= 10)
            return y * 100 + flip[v] / 100;
        return y * 10 + v;
    }
    // This is just a witness finder. Test both parities, with the empty
    // center followed by digits 0..9. If the number gets too large for
    // the shortcut, the general search is still available.
    bool literal(Big word, int k, int t, string &s) {
        Wide lo = 0, hi = 0;
        for (int i = 0; i < k; i++) {
            int a = word % 19;
            word /= 19;
            lo = lo * 10 + a;
            hi += ten[i] * a;
        }
        for (int z = -1; z <= 9; z++) {
            Wide y = lo + hi * ten[k + (z >= 0)] + ten[k] * (2 * max(0, z));
            for (int j = 1; j <= t && y < ten[38]; j++) {
                Wide r = reverseDigits(y);
                if (y == r) {
                    if (j != t)
                        throw runtime_error("wrong lower bound");
                    s += z < 0 ? '_' : char('0' + z);
                    return true;
                }
                y += r;
            }
        }
        return false;
    }
    bool find(Big v, int k, int n, int depth, int &budget, string &s) {
        if (!match(v, k, n, 2))
            return false;
        --budget;
        if (literal(v, k, n, s))
            return true;
        if (k < depth) {
            for (int a = 0; a < 19 && budget; a++) {
                s += alphabet[a];
                if (find(19 * v + a, k + 1, n, depth, budget, s))
                    return true;
                s.pop_back();
            }
        }
        return false;
    }
    string shortCenter(U v, int n) {
        string s;
        int budget = 200;
        if (find(v, 5, n, 9, budget, s))
            return s;
        budget = 4000;
        if (find(v, 5, n, 12, budget, s))
            return s;
        return {};
    }
};

// Enumerate boundary histories that can end with matching outer digits.
void getRoots(U v, int n, string &path, U reach, vector<string> &roots) {

    if (dist[v] > n)
        return;
    auto moves = outer(v);
    for (int i = 0; i < 2; i++) {
        auto e = moves[i];
        if (i && moves[0].next == e.next && moves[0].u == e.u && moves[0].same == e.same)
            continue;
        if (n == 1 && (!e.same || !(jump[e.u].pal & reach)))
            continue;
        U nz = jump[e.u](reach);
        if (!nz)
            continue;
        path.push_back(e.u);
        if (n == 1)
            roots.push_back(path);
        else
            getRoots(e.next, n - 1, path, nz, roots);
        path.pop_back();
    }
}
std::map<vector<string>, string> cache;
// A breadth-first search with all possible histories as sources. At a
// fixed depth first check all empty and one-digit centers, then extend
// each history by one pair. Earlier visits dominate later visits.
string solve(U v, int n, size_t width = 0, U rngSeed = 0, bool *exhausted = nullptr) {
    bool clipped = false;
    if (exhausted)
        *exhausted = false;
    string path;
    vector<string> roots;
    getRoots(v, n, path, (1u << 30) - 1, roots);
    if (width) {
        sort(roots.begin(), roots.end());
        roots.erase(unique(roots.begin(), roots.end()), roots.end());
    }
    if (auto a = cache.find(roots); a != cache.end())
        return a->second;
    unordered_set<string> seen;
    vector<pair<string, string>> prev;
    for (const auto &w : roots)
        if (seen.insert(w).second)
            prev.emplace_back(w, "");
    // A bounded frontier only selects witnesses. Nothing is inferred
    // from a failed trial. The lower proof uses all possible carries.
    mt19937 gen(rngSeed);
    size_t top = 0, level = 0;
    for (size_t base = 0; base < prev.size(); base = top) {
        top = prev.size();
        if (width && top - base > width) {
            clipped = true;
            for (size_t i = base; i < base + width; i++)
                swap(prev[i], prev[i + gen() % (top - i)]);
            top = base + width;
            prev.resize(top);
        }
        if (width && (++level > (K == 6 ? 340 : 100) || seen.size() > (K == 6 ? 4500000 : 3000000)))
            return {};
        string answer;
        for (size_t i = base; i < top; i++) {
            int z = center(prev[i].first);
            if (z == -1) {
                answer = prev[i].second + "_";
                break;
            }
            if (z >= 0 && answer.empty())
                answer = prev[i].second + to_string(z);
        }
        if (!answer.empty()) {

            if (roots.size() < (K == 6 ? 15000 : 201))
                return cache[roots] = answer;
            return answer;
        }
        for (size_t step = base; step < top; step++) {
            auto [w, path] = prev[step];
            int m = w.size();
            // mask[j] keeps sums admitting a chain to the last step.
            U mask[horizon + 1] = {};
            mask[m] = (1u << 19) - 1;
            for (int j = m; j-- > 0;) {
                int u = w[j];
                for (int q = 0; q < 19; q++)
                    for (auto e : edge[u][q])
                        if ((e.same || j + 1 < m) && (mask[j + 1] >> e.v & 1))
                            mask[j] |= 1u << q;
                if (!mask[j])
                    break;
            }
            string sub(m, 0);

            auto dfs = [&](auto &&self, int head, int p, int q, U reach) -> void {
                if (p == m) {
                    if (seen.insert(sub).second) {
                        prev.emplace_back(sub, path + alphabet[head]);
                    }
                    return;
                }
                int u = w[p];
                for (auto e : edge[u][q])
                    if ((e.same || p + 1 < m) && (mask[p + 1] >> e.v & 1)) {
                        if (p + 1 == m && !(jump[e.u].pal & reach))
                            continue;
                        U nxt = jump[e.u](reach);
                        if (!nxt)
                            continue;
                        sub[p] = e.u;
                        self(self, head, p + 1, e.v, nxt);
                    }
            };
            for (U bits = mask[0]; bits; bits &= bits - 1) {
                int q = countr_zero(bits);
                dfs(dfs, q, 0, q, (1u << 30) - 1);
            }
        }
    }
    if (exhausted)
        *exhausted = !clipped;
    if (width)
        return {};
    throw runtime_error("no witness for " + spelling(v));
}
// Shortest time when the high carry may be chosen afresh every step.
void init() {
    setup();
    for (int u = 0; u < 26; u++)
        jump[u].init(u);
    U n = 1;
    for (int i = 0; i < K; i++)
        n *= 19;
    dist.resize(n, 255);
    vector<U> todo;
    for (U j = n / 19; j < n; j++) {
        auto x = outer(j);
        if (x[0].same || x[1].same)
            dist[j] = 1;
        else
            todo.push_back(j);
    }
    for (int t = 2; !todo.empty() && t < 255; t++) {
        U m = 0;
        for (U j : todo) {
            auto x = outer(j);
            if (dist[x[0].next] < t || dist[x[1].next] < t)
                dist[j] = t;
            else
                todo[m++] = j;
        }
        todo.resize(m);
    }
}
// Stages for six pairs. Each pass is a stream of "word d h middle".
// A question mark means the time is only a lower bound. The cached
// distances speed up searches. The separate audit reads no cache.
constexpr U six = 19 * 19 * 19 * 19 * 19 * 19;
vector<unsigned char> labels(int pairs) {
    K = pairs;
    U size = pairs == 6 ? six : 19 * six;
    vector<array<U, 2>> next(size);
    vector<unsigned char> d(size, 255);
    vector<U> active;
    active.reserve(size - size / 19);
    for (U j = size / 19; j < size; ++j) {
        auto [a, b] = outer(j);
        if (a.same || b.same)
            d[j] = 1;
        else {
            next[j] = {a.next, b.next};
            active.push_back(j);
        }
    }
    for (int t = 1; !active.empty(); ++t) {
        U n = 0;
        for (U v : active) {
            auto [a, b] = next[v];
            if (min(d[a], d[b]) <= t)
                d[v] = t + 1;
            else
                active[n++] = v;
        }
        if (n == active.size() || t >= 254)
            throw runtime_error("infinite free distance");
        active.resize(n);
    }
    return d;
}
void prepare(const char *file) {
    ofstream cacheFile(file, ios::binary);
    if (!cacheFile)
        throw runtime_error("distance file");
    for (int k : {6, 7}) {
        auto v = labels(k);
        cacheFile.write(reinterpret_cast<const char *>(v.data()), v.size());
    }
    cacheFile.close();
    if (!cacheFile)
        throw runtime_error("writing distance file");
}

string sixWitness(Probe &p, U v, int &t) {
    // First try actual short middles. The thresholds affect only how
    // soon we switch to finding a witness by stripping outer pairs.
    for (; t <= 39; t++) {
        if (!p.live(v, 6, t))
            continue;
        string ans;
        int budget = 300;
        if (p.find(v, 6, t, 12, budget, ans))
            return ans;
        bool exhausted = false;
        ans = solve(v, t, 55, 119, &exhausted);
        if (!ans.empty())
            return ans;
        if (exhausted)
            continue;
        budget = 1000;
        if (p.find(v, 6, t, 14, budget, ans))
            return ans;
        for (auto [w, seed] :
             {pair{180, 207}, pair{850, 400}, pair{1300, 727}, pair{2100, 717}, pair{4800, 556},
              pair{3102, 3126}, pair{18000, 531}, pair{75000, 210}}) {
            ans = solve(v, t, w, seed, &exhausted);
            if (!ans.empty())
                return ans;
            if (exhausted)
                break;
        }
        if (!exhausted)
            throw runtime_error("inconclusive witness search for " + spelling(v));
    }
    throw runtime_error("time exceeds 39 for " + spelling(v));
}
void sixRun(const string &mode, const char *file) {
    if (mode == "prepare")
        return prepare(file);
    if (mode != "plan" && mode != "refine" && mode != "finish")
        throw invalid_argument("decimal_delay 6 prepare|plan|refine|finish CACHE");
    ifstream stream(file, ios::binary);
    auto read = [&](vector<unsigned char> &v, U n) {
        v.resize(n);
        if (!stream.read(reinterpret_cast<char *>(v.data()), n))
            throw runtime_error("truncated distance file");
    };
    read(dist, six);
    read(dist7, 19 * six);
    if (stream.peek() != EOF)
        throw runtime_error("trailing distance data");
    if (mode == "plan") {
        for (U i = six / 19; i < six; i++) {
            auto first = dist7.begin() + 19 * i;
            int t = *min_element(first, first + 19);
            if (t < dist[i] || t > 39)
                throw runtime_error("bad distance");
            cout << spelling(i) << " " << int(dist[i]) << " " << t << " ?\n";
        }
        return;
    }
    if (mode == "finish") {
        setup();
        for (int u = 0; u < 26; u++)
            jump[u].init(u);
    }
    Probe p;
    p.depth = mode == "refine" ? 12 : 14;
    string w, z;
    int d, t;
    while (cin >> w) {
        if (!(cin >> d >> t >> z) || w.size() != 6 || w.front() == '0' || d < 1 || t < d || t > 39)
            throw runtime_error("invalid comparison row");
        U v = 0;
        for (char c : w) {
            auto j = alphabet.find(c);
            if (j == string::npos)
                throw runtime_error("pair sum");
            v = v * 19 + U(j);
        }
        if (d != dist[v])
            throw runtime_error("free label");
        if (z == "?") {
            if (mode == "refine") {
                while (t <= 39 && !p.live(v, 6, t))
                    ++t;
                if (t > 39)
                    throw runtime_error("bound exceeds 39");
            } else
                z = sixWitness(p, v, t);
        }
        cout << w << " " << d << " " << t << " " << z << "\n";
    }
    if (!cin.eof())
        throw runtime_error("input");
}
} // namespace
int main(int argc, char **argv) try {
    if (argc == 4 && string(argv[1]) == "6") {
        ios::sync_with_stdio(false);
        cin.tie(nullptr);
        K = 6;
        sixRun(argv[2], argv[3]);
        if (!cout.flush())
            throw runtime_error("write error");
        return 0;
    }
    if (argc != 2 || string(argv[1]).size() != 1 || argv[1][0] < '1' || argv[1][0] > '5')
        throw invalid_argument("usage: decimal_delay PAIRS  (1..5)");
    K = argv[1][0] - '0';
    init();
    auto probe = K == 5 ? make_unique<Probe>() : nullptr;
    for (U j = dist.size() / 19; j < dist.size(); j++) {
        int h = dist[j];
        string answer;
        if (probe) {
            // If a witness already attains the free lower bound there
            // is no need to test any deeper exclusions for this row.
            answer = probe->shortCenter(j, h);
            if (answer.empty()) {
                while (h <= horizon && !probe->live(j, K, h))
                    ++h;
                if (h > horizon)
                    throw runtime_error("uncertified horizon");
                if (h != dist[j])
                    answer = probe->shortCenter(j, h);
                if (answer.empty()) {
                    for (U width : {500u, 3500u, 10000u, 24000u}) {
                        answer = solve(j, h, width, 116 + width);
                        if (!answer.empty())
                            break;
                    }
                }
                if (answer.empty())
                    throw runtime_error("no witness for " + spelling(j));
            }
        } else {
            for (; h <= 22; h++)
                if (possible(j, h, K, 1))
                    break;
            if (h > 22)
                throw runtime_error("uncertified horizon");
            answer = solve(j, h);
        }
        cout << spelling(j) << " " << int(dist[j]) << " " << h << " " << answer << "\n";
    }
    if (!cout)
        throw runtime_error("write error");
} catch (const std::exception &e) {
    std::cerr << e.what() << '\n';
    return 1;
}
