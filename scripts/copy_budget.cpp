// Two independent finite searches for the zero budget in base ten.
// The product relaxation uses all 342 x 6859 prefixes. The periodic
// witness search solves the column equations radially, with no prices.
#include <algorithm>
#include <array>
#include <cstdint>
#include <iostream>
#include <stdexcept>
#include <string>
#include <unordered_set>
#include <vector>

namespace {
using namespace std;
struct Arc {
    int dest, cost;
};

// Input is a little-endian tuple of pair sums, outermost first.
// kind=-1 follows the reference. Otherwise it is the given growth bit.
template <int K> Arc movePrefix(int index, int kind, int bit) {
    const int base = kind < 0 ? 18 : 19;
    int q[K], lo[K], hi[K];
    q[0] = index % base + 19 - base;
    index /= base;
    for (int j = 1; j < K; j++) {
        q[j] = index % 19;
        index /= 19;
    }
    int h = bit, c = 0;
    for (int j = K - 1; j >= 0; --j) {
        int raw = q[j] + h;
        hi[j] = raw % 10;
        h = raw / 10;
    }
    for (int j = 0; j < K; j++) {
        int raw = q[j] + c;
        lo[j] = raw % 10;
        c = raw / 10;
    }
    int up = max(h, kind), down = kind == 0 && h;
    int result = 0;
    for (int j = K - 1; j >= 0; --j) {
        int x = down ? (j ? lo[j - 1] : 0) : lo[j];
        int y = up ? (j ? hi[j - 1] : h) : hi[j];
        result = result * (j ? 19 : base) + x + y;
    }
    return {result - (19 - base), up};
}
void price() {
    constexpr int a = 18 * 19, b = 19 * 19 * 19;
    vector<array<Arc, 2>> outer(a);
    vector<array<Arc, 4>> middle(b);
    for (int i = 0; i < a; i++)
        for (int bit = 0; bit < 2; bit++)
            outer[i][bit] = movePrefix<2>(i, -1, bit);
    for (int i = 0; i < b; i++)
        for (int bit = 0; bit < 4; bit++)
            middle[i][bit] = movePrefix<3>(i, bit / 2, bit % 2);
    vector<int> current(a * b), next(a * b);
    for (int step = 1; step <= 200; step++) {
        int peak = 0;
        for (int x = 0; x < a; x++)
            for (int y = 0; y < b; y++) {
                int value = 0;
                for (auto [u, e] : outer[x])
                    for (int carry : {0, 1}) {
                        auto [v, d] = middle[y][2 * e + carry];
                        value = max(value, current[u * b + v] + 5 * d - 3);
                    }
                peak = max(peak, value);
                next[x * b + y] = value;
            }
        if (current == next) {
            cout << a * b << " " << 4 * a * b << " " << step << " " << peak << endl;
            return;
        }
        current.swap(next);
    }
    throw runtime_error("no fixed point within iteration budget");
}

// A cut has one symbol per time phase. Code 20*(a+1)+c holds
// the high offset a and the low carry c. During a double shift
// c also stores the previous low digit.
class Cycles {
    struct Step {
        int sum, symbol;
    };
    using Row = vector<Step>;
    Row table[3][220][19], root[3][19];
    string pattern;
    int n;
    unordered_set<string> dead, active;
    vector<string> path, columns;
    uint64_t calls = 0;

    void print(const string &z) const {
        int start = int(find(path.begin(), path.end(), z) - path.begin());
        int period = int(columns.size()) - start;
        if (start == 0 || period <= 0)
            throw runtime_error("invalid circuit");
        cout << start << " " << period << "\n";
        for (int i = 0; i < n; i++) {
            for (const auto &w : columns)
                cout << w[i];
            cout << "\n";
        }
    }

    bool search(const string &z) {
        if (active.contains(z)) {
            print(z);
            return true;
        }
        if (dead.contains(z))
            return false;
        if (dead.size() > 3000000 || path.size() > 500)
            throw runtime_error("vertex or depth budget");
        path.push_back(z);
        active.insert(z);
        string dest(n, 0), sums(n, 0);
        for (int start = z.empty(); start <= 18; start++) {
            auto follow = [&](auto &&self, int j, int q) -> bool {
                if (++calls > 400000000)
                    throw runtime_error("arc budget");
                if (j == n) {
                    if (q != start)
                        return false;
                    columns.push_back(sums);
                    if (search(dest))
                        return true;
                    columns.pop_back();
                    return false;
                }
                int op = pattern[j] - '0';
                const auto &edges =
                    z.empty() ? root[op][q] : table[op][static_cast<unsigned char>(z[j])][q];
                sums[j] = char('a' + q);
                for (auto [value, symbol] : edges) {
                    dest[j] = char(symbol);
                    if (self(self, j + 1, value))
                        return true;
                }
                return false;
            };
            if (follow(follow, 0, start))
                return true;
        }
        active.erase(z);
        dead.insert(z);
        path.pop_back();
        return false;
    }

  public:
    Cycles(string bits, bool outside) : pattern(bits), n(bits.size()) {
        if (!n || n > 40 || bits.find_first_not_of(outside ? "01" : "012") != string::npos)
            throw invalid_argument("bad pattern");
        for (int op = 0; op < 3; op++)
            for (int a = -1; a <= (op ? 9 : 0); a++)
                for (int c = 0; c <= (op == 2 ? 19 : 1); c++) {
                    int u = (a + 1) * 20 + c;
                    for (int q = 0; q <= 18; q++)
                        for (int carry : {0, 1}) {
                            int next = op ? q - 10 * carry : -carry;
                            int high = op ? a + carry : q + 10 * a + carry;
                            if (high < 0 || high > 9 || next < -1 || next > 9)
                                continue;
                            int low = op == 2 ? c % 10 : (q + c) % 10;
                            int lower = op == 2 ? q + c / 10 : (q + c) / 10;
                            Step move{high + low, (next + 1) * 20 + lower};
                            table[op][u][q].push_back(move);
                            if (!a && !c && q && ((!outside && op != 2) || !op || high == 1))
                                root[op][q].push_back(move);
                        }
                }
    }
    void run() {
        if (!search(""))
            throw runtime_error("no circuit for this prescribed pattern");
    }
};
} // namespace
int main(int argc, char **argv) try {
    if (argc == 2 && string(argv[1]) == "price")
        price();
    else if (argc == 3 && (string(argv[1]) == "outer" || string(argv[1]) == "middle"))
        Cycles(argv[2], string(argv[1]) == "outer").run();
    else
        throw invalid_argument("usage: copy_budget price | (outer | middle) PATTERN");
} catch (const exception &e) {
    cerr << e.what() << "\n";
    return 1;
}
