#pragma once

// Exact two-ended search for a periodic pair of finite flanks around one
// growing run. See docs/return-minima.md for the column equations.
// The two modes use different solvers on each side of a radial layer.
#include <algorithm>
#include <array>
#include <bit>
#include <cstdint>
#include <iostream>
#include <limits>
#include <numeric>
#include <sstream>
#include <stdexcept>
#include <string>
#include <utility>
#include <vector>

namespace lychrel::returns {
#ifdef WIDE_RETURN
using Key = unsigned _BitInt(256);
#else
using Key = __uint128_t;
#endif
using I = std::int64_t;
using Id = std::uint32_t;
constexpr Id none = std::numeric_limits<Id>::max();
constexpr int max_p = 24;

// At an ordinary row store the low and high carries. At an overflow store
// U = Z + C and a nonempty set of possible C. Each record represents one
// product of these sets. Never union masks from separate records.
struct Layout {
    int p, g = 0, ordinary, field;
    int index[max_p]{}, shift[max_p]{}, end[max_p]{}, weight[max_p]{};
    Key mask, choices;
    I b, n;
    explicit Layout(const std::string &word) : p(int(word.size())) {
        if (p < 2 || p > max_p || word.back() != '1' || word.find('0') == std::string::npos ||
            word.find_first_not_of("01") != std::string::npos)
            throw std::invalid_argument("schedule");
        for (int i = 0; i < p; ++i) {
            index[i] = -1;
            if (word[i] == '1') {
                index[i] = g;
                end[g++] = i;
            }
        }
        ordinary = p - g;
        choices = (Key(1) << (2 * g)) - 1;
        int h = ordinary, off = 2 * g;
        for (int i = 0; i < p; ++i)
            if (index[i] < 0) {
                shift[i] = off;
                off += 2;
                weight[i] = 1 << --h;
            }
    }

    void radix(I base) {
        b = base;
        n = b - 1;
        field = std::bit_width(std::uint64_t(b + 1));
        if (b < 3 || b > 1000000000 || 2 * p + field * g > int(8 * sizeof(Key)))
            throw std::invalid_argument("base or packed width");
        mask = (Key(1) << field) - 1;
        for (int j = 0; j < g; ++j)
            shift[end[j]] = 2 * p + field * j;
    }
    Key plain(int i, int c, int h) const { return Key(c + 2 * h) << shift[i]; }
    Key slot(int j, I u, int bits) const {
        return (Key(u + 1) << shift[end[j]]) | (Key(bits) << (2 * j));
    }
    I read(Key k, int j) const { return I((k >> shift[end[j]]) & mask) - 1; }
    int bits(Key k, int j) const { return int((k >> (2 * j)) & 3); }
    Key stable(I d) const {
        Key result = 0;
        for (int i = 0; i < p; ++i) {
            int c = 2 * d >= b;
            d = 2 * d - n * c;
            int j = index[i];
            result |= j < 0 ? plain(i, c, c) : slot(j, d, 1 << c);
        }
        return result;
    }
};

struct Edge {
    Key to;
    I low, high;
    bool operator==(const Edge &e) const {
        return to == e.to && low == e.low && high == e.high;
    }
};

// Inward cuts are singletons. For a fixed choice of all the output
// carries, the sum at a given row is affine in the initial sum.
struct Inward : Layout {
    using Layout::Layout;
    int c[max_p]{};
    I h[max_p]{}, factor[max_p]{}, bias[max_p]{};
    bool first;
    std::vector<Edge> result;

    void interval(int i, I a, I v, I lo, I hi, Key key, I lead) {
        if (i == p) {
            if ((-v) % (a - 1))
                return;
            I s = -v / (a - 1);
            if (s < lo || s > hi)
                return;
            for (int j = 0; j < g; ++j) {
                I z = s * factor[j] + bias[j];
                int C = bits(key, j) == 2;
                key |= slot(j, z + C, 0);
            }
            result.push_back({key, s - lead, lead});
            return;
        }
        int j = index[i];
        bool growth = j >= 0;
        for (int f = first && growth; f <= 1; ++f) {
            I left = a * lo + v, right = a * hi + v, add;
            if (growth) {
                add = h[i] + f;
                if (add < 0 || add > n)
                    continue;
                left = std::max(left, b * f - 1);
                right = std::min(right, b * f + n);
                factor[j] = a;
                bias[j] = v - b * f;
            } else {
                add = f - b * h[i];
                left = std::max(left, int(first) - add);
                right = std::min(right, n - add);
            }
            for (int C = 0; C <= 1; ++C) {
                I u = std::max(left, b * C - c[i]), z = std::min(right, b * C + n - c[i]);
                if (z < u)
                    continue;
                // Both numerators are nonnegative because lo >= 0.
                I start = (u - v + a - 1) / a, stop = (z - v) / a;
                if (start > stop)
                    continue;
                int mult = growth ? 1 : 2;
                Key part = growth ? Key(1) << (2 * j + C) : plain(i, C, f);
                interval(i + 1, mult * a, mult * v + c[i] + add - b * C, start, stop, key | part, add);
            }
        }
    }

    // Second method. Different outgoing bits force the pair sum n.
    // Start there and make one complete circuit in time.
    void neutral(int i, int remaining, I q, Key key, I x0, I y0) {
        if (!remaining) {
            if (q == n)
                result.push_back({key, x0, y0});
            return;
        }
        int C = q + c[i] >= b, j = index[i];
        I x = q + c[i] - b * C;
        for (int f = 0; f <= 1; ++f) {
            Key part;
            I y;
            if (j < 0) {
                if (remaining == p && h[i] == C)
                    return;
                y = q + f - b * h[i];
                part = plain(i, C, f);
            } else {
                if ((remaining == p && C == f) || (first && !f))
                    continue;
                I z = q - b * f;
                if (z < -1 || z > n)
                    continue;
                y = h[i] + f;
                part = slot(j, z + C, 1 << C);
            }
            if (y < int(first) || y > n)
                continue;
            neutral((i + 1) % p, remaining - 1, x + y, key | part, i == p - 1 ? x : x0,
                    i == p - 1 ? y : y0);
        }
    }

    void packed() {
        int fixed = 0;
        for (int i = 0; i < p; ++i) {
            if (index[i] < 0)
                fixed |= int(h[i]) << i;
            if (index[i] >= 0 || c[i] != h[i])
                neutral(i, p, n, 0, 0, 0);
        }
        // Otherwise guess only one common bit per overflow. The ordinary
        // incoming high bits form a single number H; D*s + H = -v.
        int D = (1 << ordinary) - 1;
        for (int trial = first ? (1 << g) - 1 : 0; trial < (1 << g); ++trial) {
            int out = fixed;
            for (int j = 0; j < g; ++j)
                out |= ((trial >> j) & 1) << end[j];
            I v = 0;
            for (int i = 0; i < p; ++i) {
                int C = (out >> i) & 1;
                v = (index[i] < 0 ? 2 * (v - b * C) : v + h[i] + C - b * C) + c[i];
            }
            if (v > 0)
                continue;
            for (I s = -v / D; s >= 0 && s * D >= -v - D; --s) {
                if (s > 2 * n)
                    continue;
                I H = -v - s * D, q = s, x = 0, y = 0;
                Key key = 0;
                int i = 0;
                for (; i < p; ++i) {
                    int C = (out >> i) & 1, j = index[i];
                    I z = q - b * C;
                    x = z + c[i];
                    if (j < 0) {
                        int f = bool(H & weight[i]);
                        y = z + f;
                        key |= plain(i, C, f);
                    } else {
                        if (z < -1 || z > n)
                            break;
                        y = h[i] + C;
                        key |= slot(j, z + C, 1 << C);
                    }
                    if (x < 0 || x > n || y < int(first) || y > n)
                        break;
                    q = x + y;
                }
                if (i == p && q == s)
                    result.push_back({key, x, y});
            }
        }
    }
    const std::vector<Edge> &edges(Key k, bool root, bool audit) {
        first = root;
        result.clear();
        for (int i = 0; i < p; ++i) {
            int j = index[i];
            if (root)
                c[i] = h[i] = 0;
            else if (j < 0) {
                c[i] = (k >> shift[i]) & 1;
                h[i] = (k >> (shift[i] + 1)) & 1;
            } else {
                c[i] = bits(k, j) == 2;
                h[i] = read(k, j) - c[i];
            }
        }
        if (audit)
            packed();
        else
            interval(0, 1, 0, first, first ? b : 2 * n, 0, 0);
        return result;
    }
};

// A group consists of consecutive ordinary rows and one final overflow.
// Given the inner cut, solve groups separately, then close a ring.
struct Outward : Layout {
    using Layout::Layout;
    struct Option {
        Key label;
        I start, x;
        int f;
    };
    std::vector<Option> options[max_p];
    std::vector<Key> result;

    void undo(int j, int i, int begin, Key k, I t, I x, int f, Key label) {
        if (i < begin) {
            options[j].push_back({label, t, x, f});
            return;
        }
        int C = (k >> shift[i]) & 1, H = (k >> (shift[i] + 1)) & 1;
        // A disagreement forces the two output digits 0 and n.
        for (int h = 0; h <= 1; ++h) {
            if (C != h && t != n)
                continue;
            I twice = t + b * (C + h) - H;
            if (twice < 0)
                continue;
            I q = twice / 2;
            int c = twice & 1;
            I a = q + c - b * C, y = q + H - b * h;
            if (a >= 0 && y >= 0 && a <= n && y <= n && q <= 2 * n)
                undo(j, i - 1, begin, k, q, x, f, label | plain(i, c, h));
        }
    }

    void block(int j, int begin, Key k, I t, I x, int f) {
        int stop = end[j], L = 1 << (stop - begin), C = 0, H = 0;
        for (int i = begin; i < stop; ++i) {
            C = 2 * C + int((k >> shift[i]) & 1);
            H = 2 * H + int((k >> (shift[i] + 1)) & 1);
        }
        // A disagreement can only propagate n, or move to an extreme
        // and stay within L of that extreme by the end of this block.
        bool all = t == n || t <= L || 2 * n - t <= L;
        for (int h = all ? 0 : C; h <= (all ? L - 1 : C); ++h) {
            I combined = t + b * (C + h) - H;
            if (combined < 0)
                continue;
            I start = combined / L, q = start;
            if (q > 2 * n)
                continue;
            int c = combined % L;
            Key label = 0;
            int i = begin;
            for (; i < stop; ++i) {
                int bit = 1 << (stop - i - 1);
                I low = q + bool(c & bit) - b * bool(C & bit);
                I high = q + bool(H & bit) - b * bool(h & bit);
                if (low < 0 || high < 0 || low > n || high > n)
                    break;
                q = low + high;
                label |= plain(i, bool(c & bit), bool(h & bit));
            }
            if (i == stop && q == t)
                options[j].push_back({label, start, x, f});
        }
    }

    void join(int j, const Option &v, const Option &first, Key k) {
        const auto &next = options[(j + 1) % g];
        for (const auto &w : next) {
            if (j + 1 == g && &w != &first)
                continue;
            I a = w.start - v.x;
            // For either possible outer low carry c the two digits
            // are x+c and a-c. The new U=a-f is independent of c.
            int allowed = 0;
            for (int c = 0; c <= 1; ++c)
                if (0 <= v.x + c && v.x + c <= n && 0 <= a - c && a - c <= n)
                    allowed |= 1 << c;
            if (!allowed)
                continue;
            Key y = k | v.label | slot(j, a - v.f, allowed);
            if (j + 1 == g)
                result.push_back(y);
            else
                join(j + 1, w, first, y);
        }
    }

    const std::vector<Key> &edges(Key k, bool audit) {
        result.clear();
        for (int j = 0; j < g; ++j) {
            int begin = j ? end[j - 1] + 1 : 0;
            options[j].clear();
            for (int C = 0; C <= 1; ++C)
                if (bits(k, j) & (1 << C)) {
                    I z = read(k, j) - C;
                    for (int f = 0; f <= 1; ++f) {
                        I t = z + b * f, x = t - b * C;
                        if (t < 0 || t > 2 * n || x < -1 || x > n)
                            continue;
                        if (audit)
                            block(j, begin, k, t, x, f);
                        else
                            undo(j, end[j] - 1, begin, k, t, x, f, 0);
                    }
                }
            if (options[j].empty())
                return result;
        }
        for (auto &v : options[0])
            join(0, v, v, 0);
        return result;
    }
};

// Hash all fields except the C masks. Membership uses full equality.
// An inward singleton meets an outward product iff its bit in each slot
// belongs to the product. This does not identify two different records.
inline bool meet(Key in, Key out, Key mask) {
    return ((in ^ out) & ~mask) == 0 && ((in & mask) & ~out) == 0;
}

struct Side {
    std::vector<Key> keys;
    std::vector<Id> parent, link, bins;
    Id head = 0;
    Key mask;
    size_t bucket(Key k) const {
        k &= ~mask;
        std::uint64_t h = std::uint64_t(k) ^ std::uint64_t(k >> 64) * 0x9e3779b97f4a7c15ULL;
#ifdef WIDE_RETURN
        h ^= std::uint64_t(k >> 128) * 0xbf58476d1ce4e5b9ULL;
        h ^= std::uint64_t(k >> 192) * 0x94d049bb133111ebULL;
#endif
        h = (h ^ (h >> 29)) * 0xbf58476d1ce4e5b9ULL;
        return (h ^ (h >> 32)) & (bins.size() - 1);
    }
    void clear(Key m) {
        mask = m;
        head = 0;
        keys.clear();
        parent.clear();
        link.clear();
        bins.assign(32, none);
    }
    Id add(Key k, Id from) {
        if (keys.size() == bins.size()) {
            bins.assign(2 * keys.size(), none);
            for (Id i = 0; i < keys.size(); ++i) {
                auto &id = bins[bucket(keys[i])];
                link[i] = id;
                id = i;
            }
        }
        auto &slot = bins[bucket(k)];
        for (Id i = slot; i != none; i = link[i])
            if (keys[i] == k)
                return none;
        link.push_back(slot);
        parent.push_back(from);
        slot = Id(keys.size());
        keys.push_back(k);
        return slot;
    }
    Id match(Key k, bool incoming) const {
        for (Id i = bins[bucket(k)]; i != none; i = link[i])
            if (incoming ? meet(k, keys[i], mask) : meet(keys[i], k, mask))
                return i;
        return none;
    }
    size_t pending() const { return keys.size() - head; }
};

struct Answer {
    // 'I' or 'O' means exhaustion, 'H' a witness, '?' a resource stop.
    char kind;
    I inward, outward, d = 0;
    std::vector<I> seed;
    Answer(char status, const Side &left, const Side &right)
        : kind(status), inward(1 + left.head), outward(right.head) {}
};

struct Search {
    Inward forward;
    Outward reverse;
    Side left, right;
    std::vector<I> digits;

    explicit Search(const std::string &word) : forward(word), reverse(word) {}
    // The neutral-sum method must also recover a real path through the
    // reverse masks. Read labels again, using concrete low carries.
    Answer recover(Id l, Id r, bool audit) {
        Answer a('H', left, right);
        std::vector<Key> path;
        for (Id i = l; i != none; i = left.parent[i])
            path.push_back(left.keys[i]);
        std::reverse(path.begin(), path.end());
        for (; right.parent[r] != none; r = right.parent[r])
            path.push_back(right.keys[right.parent[r]]);
        std::vector<I> low;
        Key state = 0;
        for (Key k : path) {
            bool found = false;
            for (const auto &e : forward.edges(state, a.seed.empty(), audit)) {
                if (!meet(e.to, k, forward.choices))
                    continue;
                a.seed.push_back(e.high);
                low.push_back(e.low);
                state = e.to;
                found = true;
                break;
            }
            if (!found)
                throw std::logic_error("unrealizable path");
        }
        a.seed.insert(a.seed.end(), low.rbegin(), low.rend());
        for (I d : digits)
            if (forward.stable(d) == state) {
                a.d = d;
                return a;
            }
        throw std::logic_error("wrong final cut");
    }

    Answer solve(I b, I limit, bool audit) {
        forward.radix(b);
        reverse.radix(b);
        left.clear(forward.choices);
        right.clear(forward.choices);
        for (const auto &e : forward.edges(0, true, audit))
            left.add(e.to, none);
        if (!left.pending())
            return Answer('I', left, right);
        for (I d : digits) {
            Key t = forward.stable(d);
            Id r = right.add(t, none), l = left.match(t, false);
            if (r == none)
                throw std::logic_error("duplicate terminal");
            if (l != none)
                return recover(l, r, audit);
        }
        // Finish one distance layer at a time. A first encounter is
        // shortest because the two earlier closed balls were disjoint.
        while (left.pending() && right.pending()) {
            // A small frontier can persist for millions of layers. When
            // retrying very large inputs balance total work on both sides.
            bool inward = audit && limit <= 25000000
                              ? left.pending() <= right.pending()
                              : (audit ? 3 : 2) * I(left.head) <= I(right.head);
            Side &side = inward ? left : right;
            size_t last = side.keys.size();
            while (side.head < last) {
                if (I(left.keys.size() + right.keys.size()) > limit)
                    return Answer('?', left, right);
                Id parent = side.head++;
                Key k = side.keys[parent];
                if (inward) {
                    for (auto e : forward.edges(k, false, audit)) {
                        Id l = left.add(e.to, parent);
                        if (l != none) {
                            Id r = right.match(e.to, true);
                            if (r != none)
                                return recover(l, r, audit);
                        }
                    }
                } else {
                    for (Key y : reverse.edges(k, audit)) {
                        Id r = right.add(y, parent);
                        if (r != none) {
                            Id l = left.match(y, false);
                            if (l != none)
                                return recover(l, r, audit);
                        }
                    }
                }
            }
        }
        return Answer(left.pending() ? 'O' : 'I', left, right);
    }
};

// With M=gcd(2^p-1,n) the possible middle digits obey n | (2^p-1)d
// and M | g*d. The second mode tests the second condition separately.
inline void middles(std::vector<I> &digits, I n, int p, int g, bool audit) {
    digits.clear();
    I M = std::gcd(n, (I(1) << p) - 1);
    if (audit) {
        for (I j = 1; j < M; ++j) {
            I d = (n / M) * j;
            if (g * d % M == 0)
                digits.push_back(d);
        }
    } else {
        I count = std::gcd(M, g * (n / M));
        for (I i = 1; i < count; ++i)
            digits.push_back(n / count * i);
    }
}

} // namespace lychrel::returns
