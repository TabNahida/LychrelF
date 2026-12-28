// Independent reverse-time enumeration of the first four digit-pair sums.
// The forward-time calculation in decimal_identify.py uses paired.local.
#include <array>
#include <bit>
#include <cstdint>
#include <iostream>
#include <set>
#include <string>
#include <vector>
#include <stdexcept>
namespace {
using namespace std;
using Mask = uint32_t;
constexpr Mask all = (1u << 19) - 1;
constexpr int limit = 64, max_depth = 25;
using Cut = array<int, limit>;
using Profile = array<int, 4>;
void check(bool h, const char *msg) {
    if (!h)
        throw runtime_error(msg);
}
Mask step(const Mask moves[], Mask q) {
    Mask r = 0;
    for (; q; q &= q - 1)
        r |= moves[countr_zero(q)];
    return r;
}
struct Edge {
    int sum, next;
};
struct Run {
    Mask forward[26][19]{}, inverse[26][19]{};
    vector<Edge> into[26][19];
    int p, layers;
    string bits;
    array<uint64_t, max_depth + 1> counts{};
    array<Profile, limit> known{};
    array<set<Profile>, limit> possible;
    Run(string s, int k) : p(int(s.size())), layers(k), bits(s) {
        check(4 <= k && k <= max_depth, "depth");
        check(p > 1 && p <= limit && s.find_first_not_of("01") == string::npos, "growth bits");
        for (int u = 0; u < 26; u++) {
            int a = u < 4 ? -(u / 2) : u / 2 - 3, scale = u < 4 ? 1 : 10;
            for (int r = 0; r < 19; r++)
                for (int high = 0; high < 10; high++) {
                    int low = r - high;
                    if (low < 0 || low > 9)
                        continue;
                    for (int c = 0; c <= 1; c++) {
                        int q = low + 10 * c - (u & 1);
                        if (q < 0 || q > 18)
                            continue;
                        int b = q + 10 * a - scale * high;
                        if (b < -1 || b >= scale)
                            continue;
                        int v = (u < 4 ? -2 * b : 6 + 2 * b) + c;
                        into[u][r].push_back({q, v});
                        forward[u][q] |= 1u << r;
                        inverse[u][r] |= 1u << q;
                    }
                }
        }
    }
    // Forward reachability from a prescribed starting sum followed by a
    // backward walk to the same sum. The next cut must allow a linear walk.
    void layer(int depth, const Cut &current) {
        ++counts[depth];
        if (depth == layers) {
            for (int j = 0; j < p; ++j)
                possible[j].insert(known[j]);
            return;
        }
        Cut child;
        array<Mask, limit + 1> allowed;
        for (int start = 0; start <= 18; start++) {
            allowed[0] = 1u << start;
            int j = 0;
            for (; j < p; ++j) {
                allowed[j + 1] = step(forward[current[j]], allowed[j]);
                if (!allowed[j + 1])
                    break;
            }
            if (j < p || !(allowed[p] >> start & 1))
                continue;
            auto walk = [&](auto &&self, int i, int r, Mask inner) -> void {
                if (i < 0) {
                    layer(depth + 1, child);
                    return;
                }
                for (auto [q, u] : into[current[i]][r]) {
                    if (!(allowed[i] >> q & 1))
                        continue;
                    Mask m = step(inverse[u], inner);
                    if (!m)
                        continue;
                    child[i] = u;
                    if (depth < 4)
                        known[i][depth] = q;
                    self(self, i - 1, q, m);
                }
            };
            walk(walk, p - 1, start, all);
        }
    }
    void root() {
        Cut first;
        for (int start = 1; start <= 18; start++) {
            auto walk = [&](auto &&self, int i, int q) -> void {
                if (i == p) {
                    if (q == start)
                        layer(1, first);
                    return;
                }
                known[i][0] = q;
                if (bits[i] == '1' && q >= 9) {
                    first[i] = 4 + 2 * (q - 9) + (q >= 10);
                    self(self, i + 1, 1 + q % 10);
                }
                if (bits[i] == '0' && q <= 9) {
                    first[i] = 0;
                    self(self, i + 1, 2 * q);
                    if (q < 9) {
                        first[i] = 2;
                        self(self, i + 1, 2 * q + 1);
                    }
                }
            };
            walk(walk, 0, start);
        }
        check(counts[1] == 1, "expected one labelled first row");
        cout << "D";
        for (int j = 1; j <= layers; j++)
            cout << " " << counts[j];
        cout << "\n";
        for (int j = 0; j < p; j++)
            for (auto q : possible[j]) {
                cout << j;
                for (auto x : q)
                    cout << " " << x;
                cout << "\n";
            }
    }
};
} // namespace
int main(int argc, char **argv) try {
    check(argc == 3, "decimal_identify SCHEDULE DEPTH");
    Run(argv[1], stoi(argv[2])).root();
    check(bool(cout), "output failed");
} catch (const exception &e) {
    cerr << e.what() << endl;
    return 1;
}
