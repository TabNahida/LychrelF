// Shared decimal column transitions for open temporal windows.
// A vertex stores one entire vector of mirror sums. Successive columns
// can restrict a vector, never mix different coordinates independently.
#pragma once

#include <algorithm>
#include <array>
#include <bit>
#include <cstdint>
#include <limits>
#include <stdexcept>
#include <vector>

namespace decimal_layers {
using namespace std;
using Id = uint32_t;
using Key = uint64_t;
constexpr Id all_sums = (1u << 19) - 1;
constexpr int period = 53;
constexpr Id missing = numeric_limits<Id>::max();
inline void check(bool ok, const char *message) {
    if (!ok)
        throw runtime_error(message);
}
// Signed high offset and ordinary low carry. At equal width the offset
// is -1 or 0. In a growing row it is between -1 and 9.
inline int offset(int gate) { return gate < 4 ? -(gate / 2) : (gate - 4) / 2 - 1; }
inline int radix(int gate) { return gate < 4 ? 1 : 10; }
inline int encode(int d, int a, int c) {
    check(a >= -1 && a < d && 0 <= c && c <= 1, "invalid gate");
    return (d == 1 ? -2 * a : 4 + 2 * (a + 1)) + c;
}
struct Move {
    Id before, after, label;
};
struct Relations {
    array<vector<Move>, 26> moves;
    Id out[26][19]{}, in[26][19]{};
    Relations() {
        for (int k = 0; k < 26; ++k) {
            int d = radix(k), a = offset(k), c = k & 1;
            for (int q = 0; q <= 18; ++q)
                for (int h = 0; h < 10; ++h) {
                    int b = q + 10 * a - d * h;
                    if (b < -1 || b >= d)
                        continue;
                    int e = (q + c) / 10, l = (q + c) % 10, s = h + l;
                    moves[k].push_back({Id(q), Id(s), Id(encode(d, b, e))});
                    out[k][q] |= 1u << s;
                    in[k][s] |= 1u << q;
                }
        }
    }
    static Id image(const Id *table, Id mask) {
        Id z = 0;
        while (mask) {
            z |= table[countr_zero(mask)];
            mask &= mask - 1;
        }
        return z;
    }
};
inline const Relations rule;
struct Arc {
    Id src, dst, gate;
};
struct Layer {
    Id size = 1;
    vector<Arc> edges;
};
struct Graph {
    int begin = 0;
    vector<Layer> rows;
    int length() const { return int(rows.size()) - 1; }
    explicit Graph(int steps) : rows(steps + 1) {}
    void repeat(int r) {
        check(rows.size() == period + 1 && rows.front().size == 1 && rows.back().size == 1,
              "bad seam");
        rows.pop_back();
        rows.resize(period * r + 1);
        for (int t = period; t < period * r; t++)
            rows[t] = rows[t % period];
    }
};
// The budget only chooses a consecutive subinterval AFTER both reachability
// passes. Forgetting an endpoint can add paths. It cannot delete the
// restriction of a true path. Budget exhaustion never counts as a proof.
struct Interval {
    int lo, hi;
};
inline Interval keep(const vector<Id> &sizes, size_t limit, bool anchor) {
    size_t mass = 0;
    int left = 0;
    Interval best{0, 0};
    for (int j = 0; j < int(sizes.size()); ++j) {
        mass += sizes[j];
        if (anchor && mass > limit)
            break;
        while (mass > limit)
            mass -= sizes[left++];
        if (j - left > best.hi - best.lo)
            best = {left, j};
    }
    if (best.lo >= best.hi)
        throw length_error("budget too small to retain a time interval");
    return best;
}
using Masks = vector<vector<Id>>;
// A profile supplies the initial bit mask for a sum at each time and
// column. Its depth is the number of leading columns that cannot be trimmed.
template<class Profile>
struct Lift {
    Graph &g;
    const Profile &cone;
    Masks allowed, work;
    int col;
    Lift(Graph &state, const Profile &c, int j) : g(state), cone(c), col(j) {
        for (int t = 0; t <= g.length(); ++t) {
            allowed.emplace_back(g.rows[t].size, cone.allowed(g.begin + t, col));
            work.emplace_back(g.rows[t].size);
        }
    }
    bool pass() {
        for (int t = 0; t < g.length(); ++t) {
            for (auto e : g.rows[t].edges)
                work[t + 1][e.dst] |= Relations::image(rule.out[e.gate], allowed[t][e.src]);
            for (Id i = 0; i < g.rows[t + 1].size; ++i)
                allowed[t + 1][i] &= work[t + 1][i];
        }
        if (none_of(allowed.back().begin(), allowed.back().end(), [](Id v) { return v != 0; }))
            return false;
        for (int t = g.length(); t-- > 0;) {
            fill(work[t].begin(), work[t].end(), 0);
            for (auto e : g.rows[t].edges)
                work[t][e.src] |= Relations::image(rule.in[e.gate], allowed[t + 1][e.dst]);
            for (Id i = 0; i < g.rows[t].size; ++i)
                allowed[t][i] &= work[t][i];
        }
        return true;
    }
    Id vertex(int t, Id v, Id q) const {
        return work[t][v] + popcount(allowed[t][v] & ((1u << q) - 1));
    }
    // For a short-middle census retain the possible t=0 words in base 19.
    // The innermost sum is the least significant digit.
    void extend_keys(vector<Key> &keys) const {
        vector<Key> result;
        check(allowed[0].size() == keys.size(), "initial layer out of sync");
        for (Id v = 0; v < keys.size(); ++v) {
            for (Id bits = allowed[0][v]; bits; bits &= bits - 1) {
                Id q = countr_zero(bits);
                check(result.size() == vertex(0, v, q), "initial numbering");
                result.push_back(19 * keys[v] + q);
            }
        }
        keys = move(result);
    }
    bool apply(size_t cap, vector<Key> *keys = nullptr, bool anchor = false) {
        if (!pass())
            return false;
        vector<Id> sizes;
        for (int t = 0; t <= g.length(); ++t) {
            Id n = 0;
            for (Id v = 0; v < g.rows[t].size; ++v) {
                work[t][v] = n;
                n += popcount(allowed[t][v]);
            }
            check(n > 0, "incomplete temporal path");
            sizes.push_back(n);
        }
        auto [lo, hi] = keep(sizes, cap, anchor || keys != nullptr);
        if (col < cone.depth)
            check(lo == 0 && hi == g.length(), "budget too small for reference");
        if (keys)
            extend_keys(*keys);
        vector<Layer> next(hi - lo + 1);
        for (int t = lo; t <= hi; ++t) {
            auto &layer = next[t - lo];
            layer.size = sizes[t];
            if (t == hi)
                break;
            for (auto [i, j, k] : g.rows[t].edges) {
                Id l = allowed[t][i], r = allowed[t + 1][j];
                if (!l || !r)
                    continue;
                for (auto [q, s, u] : rule.moves[k])
                    if ((l >> q & 1) && (r >> s & 1))
                        layer.edges.push_back({vertex(t, i, q), vertex(t + 1, j, s), u});
            }
        }
        g.begin += lo;
        g.rows = move(next);
        return true;
    }
};
} // namespace decimal_layers
