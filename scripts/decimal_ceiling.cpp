// Work backwards from an exact match at seven opposite sums.
#include <algorithm>
#include <array>
#include <cstdint>
#include <iostream>
#include <string>
#include <stdexcept>
#include <vector>
#include <unordered_map>
using namespace std;
namespace {
using U = uint32_t;
using Key = uint64_t;
constexpr U units = 7;
constexpr Key radix = 893871739ULL;
static_assert(19ULL * 19 * 19 * 19 * 19 * 19 * 19 == radix);
void require(bool ok, const char *why) {
    if (!ok)
        throw runtime_error(why);
}
struct Frame {
    int a, b, q;
};
Frame frame[9][4];
struct Option {
    int q, a, b;
};
struct Column {
    vector<Option> pre[19];
    void setup(int h, int l, int a, int b) {
        for (int r = 0; r <= 18; r++)
            for (int x = max(0, r - 9); x <= min(9, r); x++) {
                int y = r - x;
                for (int q = 0; q <= 18; q++) {
                    int A = q + 10 * a - h * y;
                    int C = q + b - l * x;
                    if (-1 <= A && A < h && C % 10 == 0 && 1 - l <= C / 10 && C / 10 <= 1)
                        pre[r].push_back({q, A, C / 10});
                }
            }
    }
};
struct Table {
    Column cells[11][11];
    void setup(int h, int l) {
        for (int a = -1; a < h; a++)
            for (int b = 1 - l; b <= 1; b++)
                cells[a + 1][b + 9].setup(h, l, a, b);
    }
    template <class Process> void emit(int a, int b, U y, U weight, U x, Process &apply) const {
        if (weight == radix) {
            apply(x);
            return;
        }
        for (auto s : cells[a + 1][b + 9].pre[y % 19])
            emit(s.a, s.b, y / 19, weight * 19, x + weight * s.q, apply);
    }
};
struct Arc {
    U to;
    bool advance;
};
struct Basin {
    Table ordinary, growth, shift;
    vector<Key> stack;
    unordered_map<Key, U> seen;
    vector<vector<Arc>> out;
    U add(U d, U i, U code) {
        Key k = (d * 4 + i) * radix + code;
        auto [it, ok] = seen.emplace(k, U(seen.size()));
        if (ok) {
            stack.push_back(k);
            out.emplace_back();
        }
        return it->second;
    }
    void compute() {
        ordinary.setup(1, 1);
        growth.setup(10, 1);
        shift.setup(1, 10);
        for (int d = 0; d < 9; d++)
            for (int i = 0; i < 4; i++) {
                U word = 0;
                for (int j = units; j-- > 0;)
                    word = word * 19 + frame[(d + j) % 9][i].q;
                add(d, i, word);
            }
        Key count = 0;
        for (U v = 0; v < stack.size(); v++) {
            Key k = stack[v];
            int d = (k / radix) / 4, i = (k / radix) % 4;
            for (int j = 0; j <= (i == 0); j++) {
                // The phase rotation after growth is three places.
                int h = i ? d : (d + 6 - j) % 9, t = (i + 3) % 4;
                auto [a, b, q] = frame[h][t];
                if (j) {
                    int x = (q + b) % 10, y = frame[(d + 8) % 9][0].q - x;
                    a -= y;
                    b -= x;
                    require(-1 <= a && a <= 0 && -9 <= b && b <= 1, "shift");
                }
                auto link = [&](U w) {
                    U u = add(h, t, w);
                    out[u].push_back({v, bool(j)});
                    count++;
                };
                (j ? shift : i ? ordinary : growth).emit(a, b, k % radix, 1, 0, link);
            }
            require(stack.size() < 2000000, "unexpected graph size");
        }
        cout << "B " << stack.size() << " " << count << "\n";
        vector<bool> active(stack.size(), true);
        for (int j = 0; j <= 3; j++) {
            U wrong = 0, total = 0;
            for (U u = 0; u < stack.size(); u++)
                if (active[u]) {
                    auto k = stack[u];
                    ++total;
                    if (int(k % radix % 19) != frame[k / radix / 4][k / radix % 4].q)
                        ++wrong;
                }
            cout << "S " << j << " " << total << " " << wrong << "\n";
            if (j == 3) {
                require(!wrong, "counterexample");
                break;
            }
            vector<bool> live(stack.size());
            for (U u = 0; u < stack.size(); u++)
                if (active[u])
                    for (auto e : out[u])
                        if (e.advance)
                            live[e.to] = true;
            for (U i = 0; i < 3; i++) {
                for (U u = 0; u < stack.size(); u++)
                    if (live[u] && stack[u] / radix % 4 == i)
                        for (auto e : out[u])
                            live[e.to] = true;
            }
            swap(active, live);
        }
    }
};

// The first and third increases expose an extra pair. Remove them when
// their sums match. At step nine this leaves exactly twelve digits. From
// then on test the remaining six required pairs at every step until the
// fixed exterior fails. The time limit is a guard, never a proof of failure.
struct Middle {
    using Wide = __int128_t;
    static constexpr Key top = 1000000000000ULL;
    static constexpr int limit = 72;
    Key reverse[10000]{};
    Key trials = 0;
    array<Key, limit> histogram{};

    Key flip(Key x, int width) const {
        Key r = reverse[x % 10000] * 100000000 + reverse[x / 10000 % 10000] * 10000 +
                reverse[x / 100000000 % 10000];
        return width == 13 ? 10 * r + x / top : r;
    }
    int check_tail(int d, Key digits) const {
        int width = 12, phase = 0;
        Wide y = digits, n = top;
        for (int i = 9; i < limit; i++) {
            Wide power = n / 10, low = 1;
            int j = 0;
            for (; j < 6; j++) {
                if (y / power % 10 + y / low % 10 != frame[(d + j) % 9][phase].q)
                    break;
                power /= 10;
                low *= 10;
            }
            require(j < 6, "terminal depth attained");
            Wide r = 0, a = y;
            for (int z = 0; z < width; z++, a /= 10)
                r = 10 * r + a % 10;
            auto f = frame[d][phase];
            y += r + n * f.a + f.b;
            if (phase == 3) {
                n *= 10;
                d = (d + 3) % 9;
                ++width;
            }
            if (y < 0 || y >= n)
                return i;
            phase = (phase + 1) % 4;
        }
        throw runtime_error("increase time limit");
    }
    void check_prefix(int d, int64_t sum) {
        ++trials;
        int width = 13;
        for (int i = 0; i < 9; ++i) {
            int phase = (i + 3) % 4;
            bool grow = phase == 3;
            int64_t n = width == 13 ? 10 * top : top;
            auto f = frame[d][phase];
            int64_t y = sum + n * f.a + f.b;
            if (y < 0 || y >= n * (grow ? 10 : 1))
                return;
            if (grow) {
                d = (d + 3) % 9;
                if (width == 13) {
                    if (y / n + y % 10 != frame[d][0].q)
                        return;
                    y = y / 10 % top;
                    d = (d + 1) % 9;
                }
                width = 25 - width;
            }
            if (i == 8) {
                ++histogram[check_tail(d, y)];
                return;
            }
            sum = y + flip(y, width);
        }
    }
    void enumerate(int d, int pairs, Key high, Key low, Key sum) {
        if (!pairs) {
            for (int z = 0; z < 10; z++)
                check_prefix(d, sum + 2 * z * low);
            return;
        }
        for (int q = 0; q < 19; q++)
            enumerate(d, pairs - 1, high / 10, low * 10, sum + q * (high + low));
    }
    void compute() {
        for (int j = 1; j < 10000; j++)
            reverse[j] = reverse[j / 10] / 10 + j % 10 * 1000;
        for (int d = 0; d < 9; d++) {
            auto f = frame[d][3];
            for (int q = 0; q < 19; q++) {
                // The high carry from the unexamined interior has two values.
                bool possible = false;
                for (int c = 0; c <= 1; c++) {
                    int h = f.a + (q + c) / 10;
                    if (0 <= h && h <= 9 && h + (q + f.b) % 10 == frame[(d + 3) % 9][0].q)
                        possible = true;
                }
                if (possible)
                    enumerate(d, 5, top / 10, 10, q * (top + 1));
            }
        }
        cout << "M " << trials;
        int last = limit - 1;
        while (last >= 9 && !histogram[last])
            --last;
        for (int j = 9; j <= last; j++)
            cout << " " << histogram[j];
        cout << "\n";
    }
};
} // namespace
int main() try {
    for (auto &r : frame)
        for (int i = 0; i < 4; i++) {
            auto &[a, b, q] = r[i];
            require(bool(cin >> a >> b >> q) && a >= -1 && a < (i == 3 ? 10 : 1) && b >= 0 &&
                        b <= 1 && q >= 0 && q <= 18,
                    "frame");
        }
    string extra;
    require(!(cin >> extra), "trailing input");
    Basin{}.compute();
    Middle{}.compute();
    cout.flush();
    require(bool(cout), "write");
} catch (const exception &e) {
    cerr << e.what() << endl;
    return 1;
}
