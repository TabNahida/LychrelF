// Enumerate periodic output strips using only the two ordinary column sums.
// Each starting state and ordered pair of primitive words is counted once.
#include <algorithm>
#include <array>
#include <cstdint>
#include <iostream>
#include <numeric>
#include <stdexcept>
#include <string>

namespace {
using U = std::uint64_t;

bool primitive(const std::string &s) { return (s + s).find(s, 1) == s.size(); }

struct Census {
    int b, u, v;
    std::string x, y;
    // next[first state][low digit][high digit], or -1 if impossible.
    int next[4][10][10];
    struct Step {
        int digit, state;
    };
    Step choices[4][10][2];
    int degree[4][10]{};
    int best = -1;
    U count = 0, complete = 0;
    std::string low, high;
    int initial = -1;
    Census(int base, int a, int z) : b(base), u(a), v(z), x(a, '0'), y(z, '0') {
        for (int s = 0; s < 4; s++) {
            for (int i = 0; i < b; i++)
                std::fill_n(next[s][i], b, -1);
            for (int q = 0; q <= 2 * b - 2; q++)
                for (int e = 0; e <= 1; e++) {
                    const int l = q + s / 2, h = q + e;
                    if (h / b != s % 2)
                        continue;
                    int i = l % b, j = h % b, t = 2 * (l / b) + e;
                    if (next[s][i][j] != -1 || degree[s][i] == 2)
                        throw std::logic_error("nonunique transition or degree > 2");
                    next[s][i][j] = t;
                    choices[s][i][degree[s][i]++] = {j, t};
                }
        }
    }

    void extend(int j, int s, int start) {
        if (j < v) {
            int i = x[j % u] - '0';
            for (int k = 0; k < degree[s][i]; k++) {
                const auto [digit, t] = choices[s][i][k];
                y[j] = char('0' + digit);
                extend(j + 1, t, start);
            }
            return;
        }
        if (!primitive(y))
            return;
        ++complete;
        // Five joint period boundaries force a repeated state.
        const int cap = 4 * u * v;
        for (; j < cap; j++) {
            s = next[s][x[j % u] - '0'][y[j % v] - '0'];
            if (s < 0)
                break;
        }
        if (j > best) {
            best = j;
            count = 0;
            low = x;
            high = y;
            initial = start;
        }
        if (j == best)
            ++count;
    }

    void words(int i = 0) {
        if (i < u) {
            for (int k = 0; k < b; k++) {
                x[i] = char('0' + k);
                words(i + 1);
            }
            return;
        }
        if (primitive(x))
            for (int s = 0; s < 4; s++)
                extend(0, s, s);
    }
    void run() {
        words();
        // If no primitive pair reached v the search cannot report its exact maximum.
        if (best < v)
            throw std::runtime_error("maximum below the enumerated width");
        std::cout << b << ' ' << u << ' ' << v << ' ' << (best == 4 * u * v ? -1 : best) << ' '
                  << count << ' ' << complete << ' ' << low << ' ' << high << ' ' << initial << '\n'
                  << std::flush;
    }
};
} // namespace

int main() {
    int b, u, v;
    while (std::cin >> b) {
        if (!(std::cin >> u >> v) || b < 2 || b > 10 || u < 2 || u >= v || v > 50 ||
            std::gcd(u, v) != 1)
            return 2;
        // Four starting states, b^u low words and at most two high choices per step.
        U bound = 4ULL << v;
        for (int i = 0; i < u; i++) {
            if (bound > UINT64_MAX / U(b))
                return 2;
            bound *= b;
        }
        Census(b, u, v).run();
    }
    return std::cin.eof() ? 0 : 2;
}
