// For each prescribed outer sum word (one to six pairs), find the first
// positive time attainable by any finite decimal completion.  A lower
// bound and an actual completion must agree or the program fails.
// For seven pairs this binary only searches for witnesses. See
// decimal_seven_pairs.py for the independent checks and lower proofs.
#include "decimal_bcd.hpp"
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
void getRoots(U v, int n, string &path, U reach, vector<string> &roots, int *budget = nullptr) {
    if ((budget && --*budget < 0) || dist[v] > n)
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
            getRoots(e.next, n - 1, path, nz, roots, budget);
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

// A witness search only. Pairs up to depth ten have already been tried
// in decimal_seven_pairs. Filter longer candidates by the same one-step
// conditions as in the six-pair search. Never treat a miss as a bound.
struct SevenProbe : Probe {
    using B = decimal_bcd::B;
    int target, limit;
    U rng;
    using Key = array<U, 4>;
    map<Key, string> labels;
    vector<string> recent;

    SevenProbe(int width, int time, int budget, U seed) : target(time), limit(budget), rng(seed) {
        depth = width;
    }

    static pair<B, B> ends(Big word, int k) {
        B high = 0, low = 0;
        for (int i = 0; i < k; i++) {
            int q = word % 19;
            word /= 19;
            high |= B(min(q, 9)) << (4 * i);
            low = low * 16 + max(q - 9, 0);
        }
        return {high, low};
    }

    static B join(B a, B b, int k, int z) {
        if (z < 0)
            return (a << (4 * k)) | b;
        return (a << (4 * k + 4)) | (B(z) << (4 * k)) | b;
    }

    bool valid(U v, const string &s) const {
        int k = int(s.size()) + 6;
        Big w = v;
        for (size_t j = 0; j + 1 < s.size(); j++)
            w = w * 19 + alphabet.find(s[j]);
        int z = s.back() == '_' ? -1 : s.back() - '0';
        auto [a, b] = ends(w, k);
        return decimal_bcd::hit(join(a, b, k, z), 2 * k + (z >= 0), target);
    }

    bool search(Big word, int k, int &budget, string &s) {
        if (!match(word, k, target, 2))
            return false;
        --budget;
        if (k >= 11) {
            auto [a, b] = ends(word, k);
            for (int z = -1; z <= 9; z++)
                if (decimal_bcd::hit(join(a, b, k, z), 2 * k + (z >= 0), target)) {
                    s += z < 0 ? '_' : char('0' + z);
                    return true;
                }
        }
        if (k == depth)
            return false;
        int base = 0, step = 1;
        if (rng) {
            rng = 1664525 * rng + 1013904223;
            base = (rng >> 16) % 19;
            step = 7;
        }
        for (int i = 0; i < 19 && budget; i++) {
            int a = (base + step * i) % 19;
            s += alphabet[a];
            if (search(19 * word + a, k + 1, budget, s))
                return true;
            s.pop_back();
        }
        return false;
    }

    string witness(U v) {
        // Try recent completions again when nearby sums produce similar
        // transitions. Recheck the actual integer even for a cached answer.
        for (int j = int(recent.size()) - 1; j >= 0 && j + 160 >= int(recent.size()); j--)
            if (valid(v, recent[j]))
                return recent[j];
        auto [a, b] = outer(v);
        Key key{a.next, U(a.u), b.next, U(b.u)};
        if (auto it = labels.find(key); it != labels.end()) {
            if (it->second.empty())
                return {};
            if (valid(v, it->second))
                return it->second;
        }
        string result;
        int budget = limit;
        if (search(v, 7, budget, result))
            recent.push_back(result);
        return labels[key] = result;
    }
};

// An optional bounded-width search for longer middles. Read from the
// outside in. A history is a row of letters describing a whole time
// interval. Each edge removes one pair at every time. Even children
// that will be dropped from the frontier get a chance to finish here.
namespace beam {
using decimal_bcd::B;
constexpr int maxTime = 46;

struct Back {
    U chunks[2][1024]{}, pal = 0;
    void init(int u) {
        U next[20]{};
        for (int a = 0; a < 19; ++a)
            for (auto e : edge[u][a]) {
                next[e.v] |= 1u << a;
                if (e.same)
                    pal |= 1u << a;
            }
        for (int s = 0; s < 2; s++)
            for (U i = 1; i < 1024; i++)
                chunks[s][i] = chunks[s][i & (i - 1)] | next[10 * s + countr_zero(i)];
    }
    U operator()(U mask) const {
        return chunks[0][mask & 1023] | chunks[1][mask >> 10];
    }
};
Back back[26];

struct History {
    array<unsigned char, maxTime> letters{};
    uint64_t score = 0;
    U path = 0;
    int sum = 0;
};

// A center acquires one digit per gain. The input below has at most
// 29 gains, so the empty and one-digit centers fit in 30 nibbles.
B reflect(B x, int bits) {
    return bits ? decimal_bcd::reverseBCD(x) >> (128 - bits) : 0;
}

bool advance(B &v, int &bits, int u) {
    B value = decimal_bcd::sumBCD(v, reflect(v, bits), u & 1);
    int high = int(value >> bits) + offset(u);
    if (high < 0 || high >= (u < 4 ? 1 : 10))
        return false;
    v = (value & ((B(1) << bits) - 1)) | (B(high) << bits);
    bits += 4 * (u >= 4);
    return true;
}

struct Early {
    // Four gains from one digit occupy at most twenty bits.
    U options[11]{};
    int count = 0;
};
const int keys = 26 * 26 * 26 * 26;
vector<Early> early;
uint64_t letters[maxTime][26];

void init() {
    setup();
    for (int u = 0; u < 26; u++) {
        jump[u].init(u);
        back[u].init(u);
    }
    mt19937_64 gen(0);
    for (auto &row : letters)
        for (auto &x : row)
            x = gen();
    early.resize(keys);
    for (int key = 0; key < keys; key++) {
        Early &s = early[key];
        for (int j = -1; j <= 9; j++) {
            B v = max(0, j);
            int width = j == -1 ? 0 : 4;
            int k = key;
            bool ok = true;
            for (int i = 0; i < 4; i++) {
                if (!advance(v, width, k % 26)) {
                    ok = false;
                    break;
                }
                k /= 26;
            }
            if (ok)
                s.options[s.count++] = U(v) | (U(width) << 20) | (U(j + 1) << 26);
        }
    }
}

int finish(const unsigned char *w, int n) {
    const Early &s = early[w[0] + 26 * (w[1] + 26 * (w[2] + 26 * w[3]))];
    for (int k = 0; k < s.count; k++) {
        U t = s.options[k];
        int width = t >> 20 & 63;
        B v = t & 1048575;
        bool ok = true;
        for (int i = 4; i < n; i++)
            if (!advance(v, width, w[i])) {
                ok = false;
                break;
            }
        if (ok && v == reflect(v, width))
            return int(t >> 26) - 1;
    }
    return -2;
}

uint64_t mix(uint64_t v) {
    v ^= v >> 30;
    v *= UINT64_C(0xbf58476d1ce4e5b9);
    v ^= v >> 27;
    v *= UINT64_C(0x94d049bb133111eb);
    return (v ^ (v >> 31)) | 1;
}

string search(U start, int n, int bits, int levels, U seed) {
    if (start < six || start >= 19 * six || n < 4 || n > maxTime)
        throw invalid_argument("expected a seven-pair index and a step in [4,46]");
    vector<string> roots;
    string path;
    int budget = 120000;
    getRoots(start, n, path, (1u << 30) - 1, roots, &budget);
    vector<History> prev;
    sort(roots.begin(), roots.end());
    roots.erase(unique(roots.begin(), roots.end()), roots.end());
    for (const auto &s : roots) {
        if (count_if(s.begin(), s.end(), [](int u) { return u >= 4; }) > 29)
            continue;
        History p;
        copy(s.begin(), s.end(), p.letters.begin());
        prev.push_back(p);
        int z = finish(p.letters.data(), n);
        if (z != -2)
            return z < 0 ? "_" : to_string(z);
    }
    mt19937_64 rng(seed);
    vector<pair<U, char>> paths(1);
    constexpr int logSize = 22;
    vector<uint64_t> seen(1u << logSize);
    vector<History> next(1u << bits);
    for (int depth = 1; depth <= levels && !prev.empty(); depth++) {
        uint64_t salt = rng();
        for (const auto &w : prev) {
            // A backwards pass rules out sums that cannot give equal
            // final digits. A forward pass also tracks the next pair.
            U mask[maxTime + 1];
            mask[n] = (1u << 19) - 1;
            mask[n - 1] = back[w.letters[n - 1]].pal;
            int i = n - 1;
            while (i && mask[i]) {
                mask[i - 1] = back[w.letters[i - 1]](mask[i]);
                --i;
            }
            if (i || !mask[0])
                continue;
            array<unsigned char, maxTime> sub{};
            int head;
            auto dfs = [&](auto &&self, int j, int q, U reach, uint64_t key) -> int {
                if (j == n) {
                    // Hash collisions and frontier truncation affect
                    // discovery only. A miss never proves an exclusion.
                    uint64_t h = mix(key);
                    auto &slot = seen[h >> (64 - logSize)];
                    if (h == slot)
                        return -2;
                    slot = h;
                    int z = finish(sub.data(), n);
                    if (z != -2)
                        return z;
                    uint64_t r = mix(h ^ salt);
                    auto &p = next[(r >> 1) & (next.size() - 1)];
                    if (p.score < r)
                        p = {sub, r, w.path, head};
                    return -2;
                }
                for (auto e : edge[w.letters[j]][q]) {
                    if (!(mask[j + 1] >> e.v & 1))
                        continue;
                    if (j + 1 == n && (!e.same || !(jump[e.u].pal & reach)))
                        continue;
                    U nxt = jump[e.u](reach);
                    if (!nxt)
                        continue;
                    sub[j] = e.u;
                    int z = self(self, j + 1, e.v, nxt, key ^ letters[j][e.u]);
                    if (z != -2)
                        return z;
                }
                return -2;
            };
            for (U h = mask[0]; h; h &= h - 1) {
                head = countr_zero(h);
                int z = dfs(dfs, 0, head, (1u << 30) - 1, 0);
                if (z != -2) {
                    string s(1, alphabet[head]);
                    for (U j = w.path; j; j = paths[j].first)
                        s += paths[j].second;
                    reverse(s.begin(), s.end());
                    s += z == -1 ? "_" : to_string(z);
                    return s;
                }
            }
        }
        prev.clear();
        for (auto &p : next)
            if (p.score) {
                paths.emplace_back(p.path, alphabet[p.sum]);
                p.path = U(paths.size() - 1);
                prev.push_back(p);
                p.score = 0;
            }
    }
    return {};
}
} // namespace beam

void loadSeven(const char *path) {
    K = 7;
    ifstream file(path, ios::binary | ios::ate);
    auto n = file.tellg();
    if (n != streamoff(20 * six) && n != streamoff(19 * six))
        throw runtime_error("distance file size");
    file.seekg(-streamoff(19 * six), ios::end);
    dist.resize(19 * six);
    if (!file.read(reinterpret_cast<char *>(dist.data()), dist.size()))
        throw runtime_error("distance file read");
}
void sevenBeam(char **argv) {
    int bits = stoi(argv[4]), levels = stoi(argv[5]);
    U seed = U(stoul(argv[6]));
    if (bits < 1 || bits > 16 || levels < 1 || levels > 1024)
        throw invalid_argument("decimal_delay 7 CACHE beam WIDTH_BITS LEVELS SEED");
    loadSeven(argv[2]);
    beam::init();
    U v;
    while (cin >> v) {
        int n;
        if (!(cin >> n))
            throw invalid_argument("missing time");
        auto s = beam::search(v, n, bits, levels, seed);
        cout << v << " " << (s.empty() ? "?" : s) << '\n';
    }
    if (!cin.eof() || !cout.flush())
        throw runtime_error("seven-pair beam stream");
}
void sevenRun(char **argv) {
    if (string(argv[3]) == "beam") {
        sevenBeam(argv);
        return;
    }
    int k = stoi(argv[3]), target = stoi(argv[4]), budget = stoi(argv[5]);
    if (k < 11 || k > 14 || target < 1 || target > 46 || budget < 1)
        throw invalid_argument("decimal_delay 7 CACHE DEPTH STEPS BUDGET SEED");
    loadSeven(argv[2]);
    SevenProbe p(k, target, budget, U(stoul(argv[6])));
    U v;
    while (cin >> v) {
        if (v < six || v >= 19 * six)
            throw invalid_argument("seven outer sums");
        auto s = p.witness(v);
        cout << v << " " << (s.empty() ? "?" : s) << '\n';
    }
    if (!cin.eof() || !cout.flush())
        throw runtime_error("seven-pair stream");
}
} // namespace
int main(int argc, char **argv) try {
    if (argc == 7 && string(argv[1]) == "7") {
        ios::sync_with_stdio(false);
        cin.tie(nullptr);
        sevenRun(argv);
        return 0;
    }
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
