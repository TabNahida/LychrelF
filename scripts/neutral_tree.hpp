// Paired carry states for m ordinary additions in base 2^m.
// See docs/power-of-two-preimages.md and docs/atg-carry-cuts.md.
#pragma once
#include <algorithm>
#include <bit>
#include <cstdint>
#include <stdexcept>
#include <vector>

namespace strip {
using Id = std::uint32_t;
using Word = std::vector<int>;

inline void check(bool ok, const char* message) {
    if (!ok) throw std::runtime_error(message);
}

struct Edge {
    Id dest;
    int sum, weight;
};

struct Tree {
    // The low m bits give the low carries c. Bit i of E is one
    // precisely when the two cut bits at time i are equal.
    int m, base;
    Id mask, size;

    explicit Tree(int steps): m(steps) {
        check(m>=1 && m<=15, "expected 1 through 15 time steps");
        base = 1 << m;
        mask = base-1;
        size = Id(base)*base;
    }

    static Id prefix(int t) { return (Id(1)<<t)-1; }
    static int weight(Id v) { return std::popcount(v^(v>>1)); }

    Edge move(Id v, int t, bool back=false) const {
        Id e = v>>m, c = v & mask;
        check(v<size && t>=int(std::bit_width(e)) && t<=m, "invalid move");
        Id f = prefix(t)^e;
        Id u = c^(back ? e : f);
        Id next_low = back ? c : u;
        int d = 0;
        for (int i=0; i<t; ++i) d = d*2 + (next_low>>i & 1 ? 1 : -1);
        d *= base>>t;
        return {(f<<m)|u, base-1+d, base-std::abs(d)};
    }

    template<class F> void edges(Id v, bool back, F visit) const {
        for (int t=std::bit_width(v>>m); t<=m; ++t) visit(move(v,t,back));
    }

    // Labels at both ends of the shortest projected path from the
    // tree root. Each step flips exactly the destination subset.
    static Id up(Id e) {
        Id f = 0;
        while (e) {
            f ^= e;
            e ^= prefix(std::bit_width(e));
        }
        return f;
    }

    int distance(Id v, bool to_root) const {
        Id e = v>>m, c = v & mask;
        Id adjustment = c ^ up(e) ^ (to_root ? e : 0);
        return weight(e)+2*weight(adjustment);
    }

    // Join two states by descending to the empty mask, correcting
    // the low word by two-step excursions, then ascending. For an
    // internal block require a lifetime-m move to distinguish its
    // transition from every other transition.
    Word connect(Id source, Id target, int length, bool internal) const {
        check(source<size && target<size, "invalid endpoints");
        Word first, last;
        auto descend = [&](Id e, Word& path) {
            while (e) {
                int t = std::bit_width(e);
                path.push_back(t);
                e ^= prefix(t);
            }
        };
        Id a = source>>m, b = target>>m;
        descend(a, first);
        descend(b, last);
        Id delta = ((source^target)&mask)^up(a)^a^up(b);
        if (internal && int(std::bit_width(a|b|delta)) < m)
            first.insert(first.end(), {m,m,m,m});
        for (int t=m; t>0; --t) if (delta>>(t-1) & 1) {
            first.push_back(t);
            first.push_back(t);
            delta ^= prefix(t);
        }
        check(length>=0 && first.size()+last.size()<=size_t(length), "insufficient length");
        first.resize(length-last.size(), 0);
        first.insert(first.end(), last.rbegin(), last.rend());
        if (internal)
            check(length>=2 && std::find(first.begin(),first.end(),m)!=first.end(),
                  "missing identifying move");
        Id state = source;
        Word out;
        for (int t : first) {
            Edge e=move(state,t);
            out.push_back(e.sum);
            state=e.dest;
        }
        check(state==target, "wrong endpoint");
        return out;
    }
};
}  // namespace strip
