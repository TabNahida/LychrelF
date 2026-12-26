// Raw temporal graphs in base 7. Deliberately keep all five layers
// untrimmed, with no vertex identifications or table from Lean.
#include <algorithm>
#include <array>
#include <cstdint>
#include <iostream>
#include <stdexcept>
#include <vector>

namespace {
using Id = std::uint32_t;
using Byte = std::uint8_t;
struct Edge {
    Id u, v;
    Byte growth, carry, offset, marked;
};
using Graph = std::vector<Edge>;
constexpr int cap = 11;

Graph start() {
    Graph edges;
    for (Id i : {0, 1}) for (Id s = 1; s < 13; ++s) {
        // Both incoming bits coincide for s >= 7.
        for (Id f = 0; f <= Id(s < 7); ++f) {
            const bool g = s + f >= 7;
            const Id after = s % 7 + (g ? 1 : s + f);
            const Id w = g ? 5 - 3*i : i;
            edges.push_back({13*i+s, 13*(1-i)+after, Byte(g), Byte(i), Byte(w), 0});
        }
    }
    return edges;
}

Graph extend(const Graph& edges, int layer, Id scale, Graph& terminal) {
    Graph next;
    next.reserve(14*edges.size());
    for (const auto& e : edges) {
        // Choose the new incoming carry and the *output* low digit.
        // They determine the sum on the new input pair.
        for (int c = 0; c <= 1; ++c) for (int x = 0; x < 7; ++x) {
            const int q = 7*e.carry + x - c;
            if (q < 0 || q > 12) continue;
            auto append = [&](int y, int w) {
                const bool m = layer == 1 ? c != e.carry || w != e.offset : e.marked;
                const Edge a{13*e.u+Id(q), 13*e.v+Id(x+y), e.growth, Byte(c), Byte(w), Byte(m)};
                next.push_back(a);
                // At the actual exterior the last appended sum and s coincide.
                if (!c && w == e.growth && y > 0 && Id(q) == a.u/scale % 13 &&
                    Id(x+y) == a.v/scale % 13)
                    terminal.push_back(a);
            };
            if (e.growth) {
                const int diff = q + 1 - e.offset;
                if (diff == 0 || diff == 7)
                    for (int y = 0; y < 7; ++y) append(y, y+1-diff/7);
            } else {
                append((q+e.offset)%7, (q+e.offset)/7);
            }
        }
    }
    return next;
}

// Longest walk arriving at or departing from a vertex, capped at 11.
// Read only the preceding round so cycles and sinks need no special cases.
template<bool arriving>
std::vector<Byte> depth(const Graph& edges, Id n) {
    std::vector<Byte> length(n), next(n);
    for (int h = 1; h <= cap; ++h) {
        next = length;
        for (const auto& e : edges) {
            const Id from = arriving ? e.u : e.v;
            const Id to = arriving ? e.v : e.u;
            if (length[from] == h-1) next[to] = Byte(h);
        }
        length.swap(next);
    }
    return length;
}

struct Test {
    std::size_t marked = 0;
    std::array<int, cap+1> right{};
};

Test assess(const Graph& edges, Id n) {
    const auto l = depth<true>(edges,n), r = depth<false>(edges,n);
    Test result;
    for (const auto& e : edges) if (e.marked) {
        ++result.marked;
        auto& minimum = result.right[l[e.u]];
        minimum = std::max(minimum, 1 + r[e.v]);
    }
    for (int i = cap; i > 0; --i)
        result.right[i-1] = std::max(result.right[i-1], result.right[i]);
    return result;
}
} // namespace

int main() {
    auto graph = start();
    Id n = 26, scale = 1;
    for (int k = 1; k <= 5; ++k) {
        n *= 13;
        scale *= 13;
        Graph terminal;
        graph = extend(graph, k, scale, terminal);
        // A shallower cut has to reach the exterior. Five or more
        // available layers require no exterior assumptions at all.
        const auto& test = k == 5 ? graph : terminal;
        const auto answer = assess(test, n);
        if (answer.right[7] > 4) throw std::logic_error("a marked 7+4 walk survives");
        if (k == 5) for (int i = 0; i <= 10; ++i)
            if (answer.right[i] <= 10-i)
                throw std::logic_error("a shorter window would suffice");
        std::cout << k << ' ' << n << ' ' << graph.size() << ' ' << test.size()
                  << ' ' << answer.marked;
        // 12 means no right margin up to the cap suffices.
        for (int margin : answer.right) std::cout << ' ' << margin;
        std::cout << '\n';
    }
}
