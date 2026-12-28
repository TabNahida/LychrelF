#pragma once
// Shared host-side certificate generator. It reads a short part of the
// actual sum sequence, from a full CPU integer or a checked GPU window.
// The independent audit_decimal_guard program uses decimal blocks.
#include <algorithm>
#include <bit>
#include <charconv>
#include <cstdint>
#include <stdexcept>
#include <string_view>
#include <vector>

namespace guard_frontier {
using std::bit_ceil;
using std::errc;
using std::find;
using std::from_chars;
using std::invalid_argument;
using std::min;
using std::runtime_error;
using std::string_view;
using std::vector;
using U = std::uint64_t;
constexpr U ones = ((U(1) << 60) - 1) / 31;
static constexpr U mask(int n) { return (U(1) << (5 * n)) - 1; }
static inline unsigned carryset(U v, int n) {
    U m = ones & mask(n), z = 15 * m & v;
    U G = ((v | (6 * m + z)) >> 4) & m;
    U A = (((7 * m + z) >> 4) & m) & ~G;
    U free = m & ~A;
    return free ? ((G & (-free & free)) ? 2 : 1) : 3;
}
struct Bag {
    vector<U> table, keys;
    vector<unsigned> used;
    unsigned cap;
    Bag(unsigned k) : table(bit_ceil(k * 4u), ~0ull), cap(k) {
        keys.reserve(k * 2);
        used.reserve(k * 2);
    }
    void clear() {
        for (auto j : used)
            table[j] = ~0ull;
        keys.clear();
        used.clear();
    }
    void put(U v) {
        unsigned i = ((v * 11400714819323198485ull) >> 32) & (table.size() - 1);
        while (table[i] != ~0ull) {
            if (table[i] == v)
                return;
            i = (i + 1) & (table.size() - 1);
        }
        used.push_back(i);
        table[i] = v;
        keys.push_back(v);
    }
};
// The first m sums are exact. Each tail is one alternative for
// the next len sums after them. Never append any unsupported digits.
struct Frontier {
    int m = 0, len = 0;
    U work = 0, layers = 0;
    vector<U> tails{0};
    Bag bag;
    static constexpr int maxlen = 12;
    Frontier(int depth, int cap) : m(depth), bag(cap) {}
    template <class Read> bool update(Read q, int e, int needed) {
        int j = m - 1;
        while (j >= 0 && q(j) == 9)
            --j;
        int lc = j >= 0 && q(j) > 9;
        // bit 0 allows no incoming high carry at m, bit 1 allows one.
        int poss = 0;
        for (auto w : tails) {
            poss |= carryset(w, len);
            if (poss == 3)
                break;
        }
        if (j < 0 && poss == 3)
            return false;
        int h = poss == 3 ? min(m, j + e) : m;
        if (h < needed)
            return false;
        int r = m - h, L = len;
        int wid = min(maxlen, L + r), dist = min(wid, r);
        // Digits introduced by bringing the cut towards the ends.
        U left[2]{};
        if (r) {
            // j is the first non-nine from inside, h=j+e
            int p = j - 1;
            while (p >= 0 && q(p) == 9)
                p--;
            int c = p >= 0 && q(p) > 9;
            int a = (q(j) + c) % 10;
            c = (q(j) + c) / 10;
            for (int i = 0; i < dist; i++) {
                int low = i + e ? 9 * (1 - c) : a;
                int high = i ? 9 : q(j);
                for (int bit = 0; bit < 2; bit++)
                    left[bit] |= U(low + (high + bit) % 10) << (5 * i);
            }
        }
        bag.clear();
        work += tails.size();
        layers += len;
        int n = L;
        if (!n) {
            bag.put(left[0]);
            bag.put(left[1]);
        } else {
            U msk = mask(n), one = ones & msk, top = U(1) << (5 * (n - 1));
            int rim = q(m - 1);
            U cap = mask(wid);
            for (auto tail : tails) {
                U v = tail;
                // One five-bit lane per sum. Carries pass through nines.
                U z = 15 * one & v, G = ((v | (6 * one + z)) >> 4) & one;
                U A = (((7 * one + z) >> 4) & one) & ~G;
                U low = (G << 5) & one;
                low |= lc;
                while (U more = (A & low) << 5 & one & ~low)
                    low |= more;
                U x = v + low - 10 * (G | (low & A));
                for (int bit = 0; bit < 2; bit++) {
                    U high = (G >> 5) | (bit * top);
                    while (U more = (A & high) >> 5 & ~high)
                        high |= more;
                    U cause = G | (A & high);
                    U y = v + high - 10 * cause;
                    if (e)
                        y = ((y << 5) & msk) + (rim + int(cause & 1)) % 10;
                    U out = left[cause & 1] | (((x + y) << (5 * dist)) & cap);
                    bag.put(out);
                    if (!bit && e && !(A & top))
                        break;
                }
            }
        }
        // Losing inner information is safe only if every prefix survives.
        while (bag.keys.size() > bag.cap && wid > 0) {
            --wid;
            tails.swap(bag.keys);
            bag.clear();
            for (U w : tails)
                bag.put(w & mask(wid));
        }
        tails.swap(bag.keys);
        if (tails.empty())
            throw runtime_error("empty");
        len = wid;
        m = h;
        return true;
    }
};

inline int positive(string_view arg, int cap) {
    int x;
    auto [p, ec] = from_chars(arg.data(), arg.data() + arg.size(), x);
    if (ec != errc{} || p != arg.data() + arg.size() || x < 1 || x > cap)
        throw invalid_argument("argument out of range");
    return x;
}

// Find the last non-nine before the boundary and its incoming low carry.
template <class Read, class Write> void write_cut(const Frontier &s, Read q, Write emit) {
    int p = s.m - 1;
    while (p >= 0 && q(p) == 9)
        p--;
    if (p < 0 || s.m - 1 - p > 65535)
        throw runtime_error("unresolved run of nines");
    int j = p - 1;
    while (j >= 0 && q(j) == 9)
        j--;
    emit(s.m, 4);
    emit(s.m - 1 - p, 2);
    emit(q(p), 1);
    emit(j >= 0 && q(j) > 9, 1);
}

template <class Read> void reference(const Frontier &s, Read q) {
    U literal = 0;
    for (int z = 0; z < s.len; z++)
        literal |= U(q(s.m + z)) << (5 * z);
    if (find(s.tails.begin(), s.tails.end(), literal) == s.tails.end())
        throw runtime_error("lost reference");
}
} // namespace guard_frontier
