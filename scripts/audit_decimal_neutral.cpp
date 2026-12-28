// Reverse-time independent check of bounded neutral middles.
// Generate time edges by carries, then propagate possible next columns
// backwards, including the exact starting-width convention for every layer.
#include <algorithm>
#include <array>
#include <bit>
#include <cstdint>
#include <ctime>
#include <fstream>
#include <map>
#include <iostream>
#include <stdexcept>
#include <string>
#include <vector>
namespace {
using namespace std;
using Mask = uint32_t;
constexpr Mask sums = (1U << 19) - 1, emptyword = 1U << 19, singles = 1023U << 20;
constexpr int maxSteps = 56;
void check(bool ok, const char *why) {
    if (!ok)
        throw runtime_error(why);
}
int offset(int u) { return u < 4 ? -(u / 2) : u / 2 - 3; }
struct Edge {
    int sum;
    char code;
};
struct Checker {
    vector<Edge> prev[26][19];
    Mask next[26][19]{}, back[26][30]{};
    using Row = array<int, 26>;
    vector<Row> prefix, suffix;
    vector<Mask> heads;
    // Subsets of pair sums only. Short cases use the 30-state table directly.
    void dfa(const Mask *const edges[], vector<Row> &d, vector<Mask> &masks) {
        vector<int> id(sums + 1, -1);
        masks = {0, sums};
        id[0] = 0;
        id[sums] = 1;
        for (size_t i = 0; i < masks.size(); ++i) {
            Row row;
            for (int u = 0; u < 26; u++) {
                Mask y = 0;
                for (Mask x = masks[i]; x; x &= x - 1)
                    y |= edges[u][countr_zero(x)];
                y &= sums;
                if (id[y] == -1) {
                    id[y] = int(masks.size());
                    masks.push_back(y);
                }
                row[u] = id[y];
            }
            d.push_back(row);
        }
    }
    Checker() {
        const Mask *from[26], *to[26];
        for (int u = 0; u < 26; u++) {
            from[u] = next[u];
            to[u] = back[u];
            for (int q = 0; q <= 18; q++) {
                int low = q + (u & 1);
                for (int h = 0; h <= 1; h++) {
                    int value = q + h;
                    int high = offset(u) + value / 10;
                    if (high < 0 || high > (u < 4 ? 0 : 9))
                        continue;
                    int digit = u < 4 ? value % 10 : high;
                    int code = u < 4 ? 2 * h : 6 + 2 * (q - 10 * h);
                    if (u >= 4 && (code < 4 || code > 24))
                        continue;
                    int z = digit + low % 10;
                    prev[u][z].push_back({q, char(code + low / 10)});
                    back[u][z] |= 1u << q;
                    next[u][q] |= 1u << z;
                }
            }
            for (int q = 19; q <= 29; ++q) {
                int t = q == 19 ? 1 : 10;
                int value = offset(u) * t + (u & 1) + (q == 19 ? 0 : 2 * (q - 20));
                int pow = u < 4 ? t : 10 * t;
                if (value < 0 || value >= pow)
                    continue;
                int z = pow == 100 ? value / 10 + value % 10 : pow == 10 ? 20 + value : 19;
                back[u][z] |= 1u << q;
            }
        }
        vector<Mask> tmp;
        dfa(from, prefix, heads);
        dfa(to, suffix, tmp);
    }
    int phase, initial;
    string sums0;
    uint64_t visits, hits;
    void print(int center) {
        ++hits;
        cout << "F " << phase << " " << initial << " " << (sums0.empty() ? "_" : sums0) << " "
             << center << "\n";
    }
    bool test(const string &s, int width, int z) {
        array<int, maxSteps + 2> q{}, a;
        q[0] = z < 0 ? 0 : 2 * z;
        for (int u : s) {
            int c = u & 1;
            for (int i = 0; i < width; i++) {
                int x = q[i] + c;
                c = x / 10;
                a[i] = x % 10;
            }
            c += offset(u);
            if (c < 0 || c > (u < 4 ? 0 : 9))
                return false;
            if (u >= 4)
                a[width++] = c;
            for (int i = 0; i < width; i++)
                q[i] = a[i] + a[width - 1 - i];
        }
        return true;
    }
    // Each record is a complete prefix. Build next-letter masks for
    // proper prefixes only. Reaching a terminal releases all further
    // sums, even when a longer prefix was also listed.
    struct Limit {
        Mask mask = 0;
        bool terminal = false;
    };
    map<int, map<string, Limit>> limits;
    void read(int p, int m, const char *name) {
        ifstream f(name);
        int i;
        string text;
        while (f >> i) {
            check(bool(f >> text) && i >= 0 && i < p && 2 * text.size() <= size_t(m),
                  "prefix line");
            string q;
            for (char c : text) {
                check(c >= 'a' && c <= 's', "prefix sum");
                limits[i][q].mask |= 1u << (c - 'a');
                q += c;
            }
            limits[i][q].terminal = true;
        }
        check(f.eof() && !limits.empty(), "prefix table");
    }
    void expand(const string &s, int width, bool limited) {
        Mask starts = sums;
        if (limited) {
            const auto &table = limits.at(phase);
            const auto &limit = table.at(sums0);
            limited = !limit.terminal;
            if (limited)
                starts = limit.mask;
        }
        ++visits;
        if (width < 2) {
            if (limited)
                return;
            for (int z = width ? 0 : -1; z <= (width ? 9 : -1); z++)
                if (test(s, width, z))
                    print(z);
            return;
        }
        int n = int(s.size());
        array<Mask, maxSteps + 1> available;
        int id = 1;
        available[0] = starts;
        for (int i = 0; i < n; i++) {
            if (limited) {
                Mask m = 0;
                for (Mask f = available[i]; f; f &= f - 1)
                    m |= next[int(s[i])][countr_zero(f)];
                if (!m)
                    return;
                available[i + 1] = m;
                continue;
            }
            id = prefix[id][int(s[i])];
            if (!id)
                return;
            available[i + 1] = heads[id];
        }
        string row(n, 0);
        auto select = [&](auto &&self, int i, int r, Mask look) -> void {
            if (i < 0) {
                if (width == 2 && !(look & emptyword))
                    return;
                if (width == 3 && !(look & singles))
                    return;
                sums0.push_back('a' + r);
                expand(row, width - 2, limited);
                sums0.pop_back();
                return;
            }
            for (auto [q, u] : prev[int(s[i])][r])
                if (available[i] >> q & 1) {
                    Mask t = 0;
                    if (width >= 4)
                        t = suffix[look][int(u)];
                    else
                        for (Mask m = look; m; m &= m - 1)
                            t |= back[int(u)][countr_zero(m)];
                    if (!t)
                        continue;
                    row[i] = u;
                    self(self, i - 1, q, t);
                }
        };
        for (Mask m = available[n]; m; m &= m - 1) {
            select(select, n - 1, countr_zero(m), width >= 4 ? 1 : sums | emptyword | singles);
        }
    }
    void run(int p, int r, int m, int start) {
        const string seq = p == 11 ? "00001110001" : "000100010001";
        const string carry = p == 11 ? "00111010011" : "001010110101";
        string s;
        for (int i = 0; i < p * r; i++) {
            int j = (start + i) % p;
            s += char((seq[j] == '0' ? (carry[j] == '1' ? 1 : 2) : (carry[j] == '1' ? 25 : 4)));
        }
        visits = hits = 0;
        initial = m;
        phase = start;
        if (limits.empty() || limits.contains(start))
            expand(s, m, !limits.empty());
        cout << "D " << start << " " << m << " " << hits << endl;
        cerr << start << " " << m << " " << visits << " " << hits << " "
             << double(clock()) / CLOCKS_PER_SEC << endl;
    }
};
} // namespace
int main(int argc, char **argv) try {
    check(argc == 4 || argc == 5 || (argc == 6 && string(argv[4]) == "--prefixes"),
          "audit_decimal_neutral PERIOD ROUNDS WIDTH [PHASE | --prefixes FILE]");
    int p = stoi(argv[1]), r = stoi(argv[2]), m = stoi(argv[3]);
    int start = argc == 5 ? stoi(argv[4]) : -1;
    check((p == 11 || p == 12) && r > 0 && r <= 4 && m >= 2 && m <= 48 && start >= -1 && start < p,
          "bad parameters");
    Checker checkAll;
    if (argc == 6)
        checkAll.read(p, m, argv[5]);
    for (int j = 0; j < p; j++)
        if (start < 0 || j == start)
            checkAll.run(p, r, m, j);
    check(bool(cout), "output failure");
} catch (const exception &e) {
    cerr << e.what() << endl;
    return 1;
}
