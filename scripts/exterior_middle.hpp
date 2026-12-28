#pragma once
// Decimal carry cuts for finite middle words and open rows.
// Symbol 0..3 encodes -2*a+c without growth. With growth,
// 4..25 encodes 4+2*(a+1)+c.
#include "paired_graph.hpp"
namespace middle {
using namespace std;
using paired::require;
using Mask = uint32_t;
using Total = uint64_t;
constexpr Mask sums = (1u << 19) - 1, all = (1u << 30) - 1;
constexpr int maxTime = 64;
using States = array<Mask, maxTime + 1>;

struct Arc {
    int sum;
    char key;
};

// A state of the auxiliary automaton is a pair sum (0..18), an
// empty center (19) or a one-digit center (20..29).
struct Automaton {
    vector<Arc> arc[26][19];
    Mask dest[26][30]{}, pre[26][19]{};
    int offset[26]{};
    Automaton() {
        paired::Rules rules(10);
        for (int u = 0; u < 26; ++u) {
            bool gain = u >= 4;
            const auto &col = rules.columns[gain ? paired::H : paired::O];
            int index = gain ? u - 4 : u ^ 2;
            auto [a, c] = col.cut(index);
            offset[u] = a;
            for (int q = 0; q < 19; q++)
                for (auto m : col.edges[index][q]) {
                    int d = gain ? m.next + 4 : m.next ^ 2;
                    arc[u][q].push_back({m.sum, char(d)});
                    dest[u][q] |= 1u << m.sum;
                    pre[u][m.sum] |= 1u << q;
                }
            for (int q = 19; q < 30; q++) {
                int b = q == 19 ? 1 : 10, y = (q == 19 ? 0 : 2 * (q - 20)) + a * b + c;
                int size = gain ? 10 * b : b;
                if (0 <= y && y < size)
                    dest[u][q] = 1u << (size == 1 ? 19 : size == 10 ? 20 + y : y / 10 + y % 10);
            }
        }
    }
    static Mask step(const Mask *edges, Mask set) {
        Mask s = 0;
        for (; set; set &= set - 1)
            s |= edges[countr_zero(set)];
        return s;
    }
    Mask left(const string &w, Mask last, States &viable) const {
        viable[w.size()] = last;
        for (int i = int(w.size()); i-- > 0;) {
            last = step(pre[int(w[i])], last);
            if (!last)
                return 0;
            viable[i] = last;
        }
        return last;
    }
    Mask right(const string &w, Mask start) const {
        for (int u : w) {
            start = step(dest[u], start);
            if (!start)
                break;
        }
        return start;
    }

    // Exact arithmetic for the two short starting widths. A cyclic
    // endpoint word has at most 32 gains, so signed 128 bits suffice.
    bool shortCenter(const string &w) const {
        for (int z = -1; z < 10; z++) {
            __int128_t size = z < 0 ? 1 : 10, v = max(z, 0);
            bool ok = true;
            for (int u : w) {
                __int128_t y = v + offset[u] * size + (u & 1);
                for (auto k = size / 10; k; k /= 10) {
                    y += (v % 10) * k;
                    v /= 10;
                }
                if (u >= 4)
                    size *= 10;
                if (y < 0 || y >= size) {
                    ok = false;
                    break;
                }
                v = y;
            }
            if (ok)
                return true;
        }
        return false;
    }
};

} // namespace middle
