#pragma once
// Independent lower bounds from place-value polynomials. The five-pair table
// is self-contained. For six pairs, Python must close every reported interval
// by exhausting its graph of possible finite centers.
#include <algorithm>
#include <array>
#include <cstdint>
#include <iostream>
#include <stdexcept>
#include <string>
#include <string_view>
#include <vector>
namespace prefix_audit {
using namespace std;
using U = uint64_t;

constexpr string_view alphabet = "0123456789ABCDEFGHI";
inline void require(bool v, const char *msg) {
    if (!v)
        throw runtime_error(msg);
}

struct Arc {
    U next;
    bool match;
    int flag;
};
// Full high and low orientations of the same block. In the growing
// case, shift the high digits by one. The discarded digit is crucial
// for the next carry restriction.
inline array<Arc, 2> moves(U word, int k) {
    U high = 0, low = 0, m = 1;
    for (int j = 0; j < k; ++j) {
        int q = word % 19;
        word /= 19;
        high += q * m;
        m *= 10;
        low = 10 * low + q;
    }
    array<Arc, 2> edges{};
    for (int bit : {0, 1}) {
        U a = high + bit, b = low % m;
        int flag = 2;
        if (a >= m) {
            if (bit && low < m && a % 10 == 0)
                flag = 0;
            if (!bit && low >= m && a % 10 == 9)
                flag = 1;
            a /= 10;
        }
        bool match = true;
        U y = 0;
        for (U p = m / 10; p; p /= 10) {
            U x = a / p, z = b % 10;
            match &= x == z;
            y = 19 * y + x + z;
            a %= p;
            b /= 10;
        }
        edges[bit] = {y, match, flag};
    }
    return edges;
}

struct Cell {
    U tag = 0;
    uint8_t safe = 0, possible = 255;
};
template <int pairs> class Audit {
    static_assert(pairs == 5 || pairs == 6);
    static constexpr int maximum = pairs == 5 ? 12 : 14;
    static constexpr int cells = 19 * 19 * 19 * 19 * 19 * (pairs == 6 ? 19 : 1);
    // The number of slots only affects speed. The key is checked in full.
    vector<Cell> memo = vector<Cell>(1u << 22);
    array<U, maximum + 1> scale{};
    vector<uint8_t> distance = vector<uint8_t>(cells, 0);
    vector<uint8_t> target = vector<uint8_t>(cells, 0);
    int deepest = 0;

    bool possible(U q, int k, int t, int f) {
        if (distance[q / scale[k]] > t)
            return false;
        // 2*19^k <= 2*19^k+q < 3*19^k, disjoint across depths.
        // Even (3*19^14)*3 fits in 64 bits. Only the slot hash wraps.
        U tag = (q + 2 * scale[k] * cells) * 3 + f;
        Cell &slot = memo[(tag * UINT64_C(0x9e3779b97f4a7c15)) >> (64 - 22)];
        Cell v = slot.tag == tag ? slot : Cell{tag};
        if (t <= v.safe)
            return false;
        if (t >= v.possible)
            return true;
        auto step = moves(q, k);
        for (int i : {0, 1}) {
            if (f != 2 && f != i)
                continue;
            auto a = step[i];
            if (a.match || (t > 1 && possible(a.next, k, t - 1, a.flag))) {
                v.possible = t;
                slot = v;
                return true;
            }
        }
        v.safe = t;
        slot = v;
        return false;
    }

    bool excludes(U q, int k, int t) {
        deepest = max(deepest, k);
        if (!possible(q, k, t, 2))
            return true;
        if (k == maximum)
            return false;
        // The next opposite sum also exists after crossing the middle,
        // by reading the full word in each direction and padding with 0.
        for (int d = 0; d <= 18; ++d)
            if (!excludes(19 * q + d, k + 1, t))
                return false;
        return true;
    }

  public:
    void verify() {
        scale[pairs] = 1;
        for (int k = pairs + 1; k <= maximum; ++k)
            scale[k] = 19 * scale[k - 1];
        string word, center;
        int d, t;
        for (int j = cells / 19; j < cells; ++j) {
            if constexpr (pairs == 5) {
                require(bool(cin >> word) && word.size() == pairs, "row width");
                int id = 0;
                for (char c : word) {
                    auto a = alphabet.find(c);
                    require(a != string_view::npos, "alphabet");
                    id = 19 * id + int(a);
                }
                require(id == j, "row order");
            }
            require(bool(cin >> d >> t >> center), "truncated row");
            require(d > 0 && d <= t && t <= (pairs == 5 ? 30 : 39), "time");
            distance[j] = d;
            target[j] = t;
        }
        require(!(cin >> word) && cin.eof(), "trailing record");
        // Positive distances satisfying these equations are exact. Both
        // successors are checked before using any label for pruning.
        for (int j = cells / 19; j < cells; ++j) {
            auto [x, y] = moves(j, pairs);
            require(x.next >= cells / 19 && x.next < cells && y.next >= cells / 19 &&
                        y.next < cells,
                    "illegal sum successor");
            int d = (x.match || y.match) ? 1 : 1 + min(distance[x.next], distance[y.next]);
            require(distance[j] == d, "incorrect free distance");
        }
        array<int, maximum + 1> widths{};
        for (int j = cells / 19; j < cells; ++j) {
            deepest = pairs;
            int n = target[j] - 1;
            while (distance[j] <= n && !excludes(j, pairs, n)) {
                if constexpr (pairs == 5)
                    throw runtime_error("missing lower bound at code " + to_string(j));
                --n;
            }
            if (n + 1 < target[j]) {
                cout << "extra " << j << " " << n + 1 << " " << int(target[j]) - 1 << "\n";
            }
            ++widths[deepest];
        }
        for (int k = pairs; k <= maximum; ++k)
            cout << k << " " << widths[k] << "\n";
        require(bool(cout.flush()), "write");
    }
};
} // namespace prefix_audit
