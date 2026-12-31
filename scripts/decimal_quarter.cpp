// Two one-sided reachability calculations on three decimal digit sums.
// A bit j means "a cost of exactly j is possible". Costs above five
// cannot return, so they need no bit. Every entry is checked in Lean.
#include <algorithm>
#include <array>
#include <iomanip>
#include <iostream>
#include <stdexcept>

namespace {
constexpr int range = 19;
constexpr int count = range * range * range;
constexpr int potential[range] = {0, 4, 3, 2, 2, 2, 1, 1, 1, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0};

struct Edge {
    int to = 0, cost = 0;
};

struct Record {
    int past = 0, future = 0;
    unsigned left = 0, right = 0;
    bool operator==(const Record &) const = default;
};
std::array<Record, count> table;
std::array<std::array<Edge, 2>, count> arcs;

Edge image(int v, int bit) {
    // Add the three paired sums as ordinary decimal numbers in opposite
    // orders. A carry into the high side is the only free bit.
    int a = v / (range * range), b = (v / range) % range, c = v % range;
    int low = a + 10 * b + 100 * c, high = c + 10 * b + 100 * a + bit;
    int e = high >= 1000;
    if (e)
        high /= 10;
    int x = low % 10 + high / 100;
    int y = low / 10 % 10 + high / 10 % 10;
    int z = low / 100 % 10 + high % 10;
    int u = 4 * e + potential[a] - 1 - potential[x];
    if (u < 0 || u > 3 || x == 0)
        throw std::runtime_error("invalid transition");
    return {(x * range + y) * range + z, u};
}

void solve() {
    for (int v = range * range; v < count; v++)
        arcs[v] = {image(v, 0), image(v, 1)};
    bool changed;
    do {
        changed = false;
        for (int v = range * range; v < count; v++) {
            auto &s = table[v];
            Record before = s;
            if (s.past == 9)
                s.left |= 1;
            if (s.future == 9)
                s.right |= 1;
            for (Edge edge : arcs[v]) {
                auto &t = table[edge.to];
                Record old = t;
                if (!edge.cost) {
                    t.past = std::max(t.past, std::min(9, s.past + 1));
                    s.future = std::max(s.future, std::min(9, t.future + 1));
                }
                t.left |= (s.left << edge.cost) & 63;
                s.right |= (t.right << edge.cost) & 63;
                changed |= old != t;
            }
            changed |= before != s;
        }
    } while (changed);
}
} // namespace

int main() try {
    solve();
    std::cout << std::hex << std::setfill('0');
    // One row per outer sum. The least significant field uses b=c=0.
    for (int a = 1; a < range; a++) {
        for (int j = range * range - 1; j >= 0; j--) {
            const auto &v = table[a * range * range + j];
            std::cout << std::setw(5)
                      << ((v.right << 14) | (v.left << 8) | (v.future << 4) | v.past);
        }
        std::cout << '\n';
    }
    return std::cout.good() ? 0 : 1;
} catch (const std::exception &e) {
    std::cerr << e.what() << '\n';
    return 1;
}
