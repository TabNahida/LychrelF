// A worst-case middle for a specified reference growth history.
// The incoming carry at the inner edge is free at every step.
// The outer digit sum is the least significant base-19 digit of an id.
#include <algorithm>
#include <array>
#include <charconv>
#include <fstream>
#include <iostream>
#include <numeric>
#include <stdexcept>
#include <string>
#include <vector>
namespace {
using namespace std;
void check(bool ok, const char *msg) {
    if (!ok)
        throw runtime_error(msg);
}
int parse(string s, int low, int high) {
    int n = 0;
    auto [end, error] = from_chars(s.data(), s.data() + s.size(), n);
    check(error == errc{} && end == s.data() + s.size() && n >= low && n <= high,
          "integer out of range");
    return n;
}

struct Edge {
    unsigned dest, cost;
};
struct Block {
    int count = 1;
    vector<array<Edge, 4>> moves;
    explicit Block(int k) {
        for (int j = 0; j < k; j++)
            count *= 19;
        moves.resize(count);
        for (int i = 0; i < count; i++) {
            unsigned q[5], x[5], y[5];
            for (int j = 0, z = i; j < k; j++, z /= 19)
                q[j] = z % 19;
            for (unsigned bit = 0; bit < 2; bit++) {
                unsigned h = bit, c = 0;
                for (int j = k - 1; j >= 0; --j) {
                    unsigned l = q[j] + h;
                    h = l / 10;
                    y[j] = l % 10;
                }
                for (int j = 0; j < k; ++j) {
                    unsigned l = q[j] + c;
                    c = l / 10;
                    x[j] = l % 10;
                }
                for (unsigned e = 0; e < 2; e++) {
                    unsigned m = 0, d = h | e;
                    for (int j = k - 1; j >= 0; j--) {
                        unsigned high = d ? (j ? y[j - 1] : h) : y[j];
                        unsigned low = d > e ? (j ? x[j - 1] : 0) : x[j];
                        m = 19 * m + high + low;
                    }
                    moves[i][2 * e + bit] = {m, d};
                }
            }
        }
    }
};

struct Arcs {
    unsigned x, y;
};
void solve(int k, const char *orbit, const char *prices, int window) {
    string title, bits;
    ifstream f(orbit);
    f >> title >> bits;
    check(title == "growth" && bits.size() >= 1 && bits.size() <= 10000000 &&
              bits.find_first_not_of("01") == string::npos,
          "bad trajectory");
    int n = bits.size(), range = 1 << window;
    unsigned char cost[6859];
    ifstream g(prices, ios::binary);
    check(g.read(reinterpret_cast<char *>(cost), sizeof cost) && g.peek() == EOF && !g.bad(),
          "bad price table");
    int low = *min_element(cost, cost + 6859), high = *max_element(cost, cost + 6859);
    check(high - low <= 5 && high <= 10, "price range");
    Block y(k);
    // A sentinel one precedes the last 'window' growth bits. Shorter
    // histories keep their own sentinel. 'used' marks actual transitions.
    vector<int> hist(n + 1, 1);
    vector<char> used(4 * range);
    auto next = [range](int h) { return h < 2 * range ? h : range + h % range; };
    for (int i = 0; i < n; i++) {
        int h = hist[i] * 2 + bits[i] - '0';
        hist[i + 1] = next(h);
        used[h] = 1;
    }
    vector<vector<unsigned>> R(range * 2);
    vector<vector<Arcs>> T(range * 4);
    vector<unsigned> num(y.count, ~0u), all(y.count);
    iota(all.begin(), all.end(), 0);
    unsigned generation = 0;
    // Reachability from the entire set under a window of bits suffices.
    // Transitions are checked to stay in the next set even after a shift.
    auto make = [&](auto &&self, int prefix, vector<unsigned> &active) -> void {
        if (prefix >= range) {
            R[prefix] = move(active);
            return;
        }
        for (int bit : {0, 1}) {
            int p = 2 * prefix + bit;
            if (p >= range && !used[2 * p] && !used[2 * p + 1] && p != hist[n])
                continue;
            vector<unsigned> reached;
            ++generation;
            for (auto j : active) {
                for (auto h : {0, 1}) {
                    auto id = y.moves[j][bit * 2 + h].dest;
                    if (num[id] != generation) {
                        num[id] = generation;
                        reached.push_back(id);
                    }
                }
            }
            self(self, p, reached);
        }
        if (used[prefix * 2] || used[prefix * 2 + 1] || prefix == hist[n])
            R[prefix] = move(active);
    };
    make(make, 1, all);
    for (int h = 2; h < 4 * range; h++)
        if (used[h]) {
            auto &src = R[h / 2], &dst = R[next(h)];
            auto &t = T[h];
            t.reserve(src.size());
            check(!src.empty() && !dst.empty(), "no states");
            for (unsigned i = 0; i < dst.size(); i++)
                num[dst[i]] = i;
            for (auto j : src) {
                auto encode = [&](int bit) {
                    auto [z, c] = y.moves[j][2 * (h % 2) + bit];
                    auto id = num[z];
                    check(id < dst.size() && dst[id] == z, "lost a possible continuation");
                    return id * 2 + c;
                };
                t.push_back({encode(0), encode(1)});
            }
        }
    vector<unsigned> a(y.count), b(y.count);
    for (size_t i = 0; i < R[hist[n]].size(); i++)
        a[i] = cost[R[hist[n]][i] % 6859];
    // Six units per charge dominate the range of the terminal price.
    // The same maximizing path therefore maximizes 5*charges+price.
    for (int i = n; i-- > 0;) {
        const auto &t = T[2 * hist[i] + bits[i] - '0'];
        for (unsigned j = 0; j < t.size(); j++) {
            auto [p, q] = t[j];
            b[j] = max(a[p >> 1] + 6u * (p & 1), a[q >> 1] + 6u * (q & 1));
        }
        swap(a, b);
    }
    check(R[1].size() == a.size(), "incomplete initial domain");
    int v = *max_element(a.begin(), a.end());
    int d = (v - low) / 6;
    cout << n << " " << d << " " << v - d - 3 * n << "\n";
}
} // namespace
int main(int argc, char **argv) try {
    check(argc == 5, "usage: decimal_copy PAIRS ORBIT PRICES HISTORY");
    solve(parse(argv[1], 3, 5), argv[2], argv[3], parse(argv[4], 0, 7));
} catch (const exception &e) {
    cerr << e.what() << '\n';
    return 1;
}
