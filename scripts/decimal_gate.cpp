// Necessary condition for consecutive rounds from an exterior cut.
// Follow the two k-digit sums as whole blocks. One further pair is left
// open, with its possible sums propagated as a 19-bit mask. We impose the
// chosen path in round one, then permit any path in its group each round.
// Only apply a depth-k output when the initial middle has >= 2k+2 digits.
#include <algorithm>
#include <charconv>
#include <array>
#include <bit>
#include <cstdint>
#include <ctime>
#include <fstream>
#include <iostream>
#include <map>
#include <stdexcept>
#include <string>
#include <string_view>
#include <vector>
using namespace std;
namespace {
using U = uint32_t;
int number(string_view s, int limit) {
    int x = 0;
    auto [p, e] = from_chars(s.data(), s.data() + s.size(), x);
    if (e != errc{} || p != s.data() + s.size() || x < 1 || x > limit)
        throw invalid_argument("out of range");
    return x;
}
int delta(int u) { return u < 4 ? -(u / 2) : u / 2 - 3; }
using Key = __uint128_t;
using W = uint64_t;
using I = int64_t;
constexpr U all = (1u << 19) - 1;
struct Entry {
    Key tag = 0;
    U mask = 0, stamp = 0;
};
struct Test {
    vector<Entry> saved;
    vector<int> ra, rb;
    I split, shift;
    U dest[26][19]{}, lo[26][1024]{}, hi[26][512]{};
    I n = 0;
    W count = 0;
    U stamp = 0;
    Test() : saved(1 << 22) {
        for (int u = 0; u < 26; u++) {
            int a = delta(u), scale = u < 4 ? 1 : 10;
            for (int x = 0; x < 19; x++)
                for (int c = 0; c <= 1; c++) {
                    int h = (x + 10 * a + c) / scale;
                    if (x + 10 * a + c < 0 || h > 9)
                        continue;
                    int v = h + (x + (u & 1)) % 10;
                    dest[u][x] |= 1u << v;
                }
            for (U j = 1; j < 1024; j++)
                lo[u][j] = lo[u][j & (j - 1)] | dest[u][countr_zero(j)];
            for (U j = 1; j < 512; j++)
                hi[u][j] = hi[u][j & (j - 1)] | dest[u][10 + countr_zero(j)];
        }
    }
    U advance(int u, U m) const { return lo[u][m & 1023] | hi[u][m >> 10]; }
    void layer(int k) {
        n = 1;
        for (int i = 0; i < k; i++)
            n *= 10;
        split = 1;
        for (int j = 0; j < k / 2; j++)
            split *= 10;
        shift = n / split;
        auto fill = [](vector<int> &r, int sz) {
            r.resize(sz);
            for (int i = 0; i < sz; i++)
                r[i] = r[i / 10] / 10 + (i % 10) * (sz / 10);
        };
        fill(ra, split);
        fill(rb, shift);
    }
    I flipped(I x) const { return ra[x % split] * shift + rb[x / split]; }
    struct Arc {
        int next;
        I co;
        int u;
    };
    struct Node {
        vector<Arc> out;
    };
    vector<Node> nodes;
    int stride, rounds;
    int group(const vector<pair<int, string>> &words, int r) {
        rounds = r;
        nodes.assign(1, Node{});
        for (auto &[id, w] : words) {
            if (w.size() != 12)
                throw runtime_error("bad width");
            int j = 0, t = 0;
            for (auto ch : w) {
                int u = ch - 'a', v = -1;
                if (u < 0 || u >= 26)
                    throw runtime_error("bad cut");
                for (auto e : nodes[j].out)
                    if (e.u == u)
                        v = e.next;
                if (v < 0) {
                    v = t == 11 ? 0 : int(nodes.size());
                    if (v)
                        nodes.emplace_back();
                    nodes[j].out.push_back({v, delta(u) * n, u});
                }
                ++t;
                j = v;
            }
        }
        // Duplicate every first path as a chain leading into the root
        // of the shared trie. No path id is lost when two paths overlap.
        int start = nodes.size() + 11;
        for (auto &[id, w] : words) {
            int now = 0;
            for (int j = 11; j >= 0; j--) {
                int u = w[j] - 'a';
                nodes.push_back({{{now, delta(u) * n, u}}});
                now = nodes.size() - 1;
            }
        }
        stride = nodes.size() + 1;
        if (Key(2 * n) * Key(2 * n) > ~Key(0) / (stride * (rounds + 1)))
            throw runtime_error("large tag");
        if (!++stamp)
            throw runtime_error("epochs");
        return start;
    }
    bool call(int row, int length, I h, I l, U m) {
        if (!m)
            return false;
        // h and l are opposite orientations of a block of sums, before
        // applying the outer cut. Both are in [0,2*n). At a shared root
        // a complete round has just ended.
        if (row == 0 && !--length)
            return true;
        Key key = ((Key(h) * (2 * n) + l) * (stride * (rounds + 1)) + row + stride * length) + 1;
        Entry &e = saved[((W(key) ^ W(key >> 64)) * UINT64_C(0x9e3779b97f4a7c15)) >> (64 - 22)];
        // Key equality includes the layer/group epoch. Eviction only
        // causes recomputation. No untested sum is marked dead.
        U dead = e.stamp == stamp && e.tag == key ? e.mask : 0;
        m &= ~dead;
        if (!m)
            return false;
        ++count;
        for (auto a : nodes[row].out) {
            I hi = h + a.co, lo = l + (a.u & 1);
            int c = lo >= n;
            lo -= n * c;
            auto go = [&](I y, int u) {
                U nxt = advance(u + c, m);
                return nxt && call(a.next, length, y + flipped(lo), lo + flipped(y), nxt);
            };
            if (a.u < 4) {
                if (0 <= hi && hi < n && go(hi, 0))
                    return true;
                if (-1 <= hi && hi < n - 1 && go(hi + 1, 2))
                    return true;
            } else if (-1 <= hi && hi < 10 * n) {
                // Either inner carry can give a quotient. They differ
                // precisely at a remainder of 9 (before adding the bit).
                I y = (hi + 1) / 10;
                if (y < n && go(y, 6 + 2 * (hi - 10 * y)))
                    return true;
                if (hi == 10 * y - 1 && y && go(y - 1, 24))
                    return true;
            }
        }
        e = {key, m | dead, stamp};
        return false;
    }
    vector<W> run(int k, int j, const vector<W> &last) {
        vector<W> out;
        // Projecting any successful path onto its first k-1 pairs also
        // satisfies the previous open test. Extend only those prefixes.
        for (W parent : last) {
            W x = parent;
            I h = 0, l = 0, m = 1;
            for (int i = 1; i < k; i++) {
                int q = x % 19;
                x /= 19;
                h += q * m;
                l = 10 * l + q;
                m *= 10;
            }
            for (int q = 0; q < 19; q++)
                if (call(j, rounds, 10 * h + q, q * m + l, all))
                    out.push_back(parent * 19 + q);
        }
        return out;
    }
};
} // namespace
int main(int argc, char **argv) try {
    if (argc != 4)
        throw invalid_argument("decimal_gate DEPTH ROUNDS STEM");
    int upto = number(argv[1], 12), rounds = number(argv[2], 24);
    string stem = argv[3];
    int first, group;
    map<int, vector<pair<int, string>>> rows;
    map<int, vector<W>> possible;
    while (cin >> first) {
        if (!(cin >> group) || possible.contains(first) || rows[group].size() >= 4096)
            throw runtime_error("row id or group");
        string w;
        int gains = 0;
        for (int j = 0; j < 12; j++) {
            int c;
            if (!(cin >> c) || c < 0 || c >= 26)
                throw runtime_error("letter");
            w += char('a' + c);
            gains += c >= 4;
        }
        if (gains != 3)
            throw runtime_error("growth");
        rows[group].emplace_back(first, w);
        possible[first] = {0};
    }
    if (!cin.eof() || rows.empty())
        throw runtime_error("rows");
    Test a;
    for (int k = 1; k <= upto; ++k) {
        a.layer(k);
        a.count = 0;
        int j = 0;
        for (auto &[g, words] : rows) {
            int p = a.group(words, rounds);
            for (auto &[id, w] : words) {
                auto &v = possible[id];
                if (!v.empty())
                    v = a.run(k, p, v);
                p += 12;
                if (k >= 4 && ++j % 50 == 0)
                    cerr << "at " << k << " " << j << " " << a.count << " "
                         << double(clock()) / CLOCKS_PER_SEC << endl;
            }
        }
        ofstream f(stem + to_string(k));
        W total = 0;
        int live = 0;
        for (auto &[i, v] : possible)
            if (v.size()) {
                ++live;
                total += v.size();
                f << i << " " << v.size();
                for (auto x : v)
                    f << " " << x;
                f << "\n";
            }
        f.close();
        if (!f)
            throw runtime_error("write");
        cerr << k << " " << a.count << " " << total << " " << live << " "
             << double(clock()) / CLOCKS_PER_SEC << endl;
    }
} catch (const exception &e) {
    cerr << e.what() << endl;
    return 1;
}
