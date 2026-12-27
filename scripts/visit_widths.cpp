// Resolve *exact* sets of palindrome times and all possible widths for
// the exceptional (base,delay,time) triples. Unlike the two range scans,
// enumerate every candidate outward low carry word directly.
#include <algorithm>
#include <bit>
#include <cstdint>
#include <gmpxx.h>
#include <iostream>
#include <map>
#include <stdexcept>
#include <tuple>
#include <utility>
#include <vector>

namespace {
struct Cut {
    int h, l, a, f, u, v;
    auto operator<=>(const Cut &) const = default;
    Cut mirror() const { return {l, h, f, a, v, u}; }
};
constexpr Cut start{1, 0, 0, 0, 1, 0};
struct Vertex {
    Cut cut;
    int quiet, parent, depth;
    bool ready = false;
    bool odd = false;
    std::vector<int> arcs{};
};
struct Hit {
    int width, end;
};
struct Spectrum {
    int b, r, required, possible, m;
    std::vector<Vertex> graph;
    std::map<std::pair<Cut, int>, int> ids;
    std::map<int, Hit> first;

    int index(Cut q, int quiet, int parent) {
        auto [it, add] = ids.emplace(std::pair{q, quiet}, int(graph.size()));
        if (add) {
            if (graph.size() >= 2000000)
                throw std::runtime_error("unresolved frontier");
            graph.push_back({q, quiet, parent, parent == -1 ? 0 : graph[parent].depth + 1});
        }
        return it->second;
    }

    void expand(int id) {
        if (graph[id].ready)
            return;
        graph[id].ready = true;
        Cut s = graph[id].cut;
        int mask = graph[id].quiet;
        for (int v = 0; v < 2; ++v) {
            int y = s.l - s.v + b * v;
            if (y < 0 || y > 2 * b - 2)
                continue;
            int top = y - b * s.u;
            if (top < -1 || top >= b)
                continue;
            for (int d = 0; d < m; ++d) {
                if (d & required)
                    continue;
                auto prod = std::int64_t(b) * (s.a + d) + y - s.f;
                if (prod < 0)
                    continue;
                int c = int(prod % m), sum = int(prod / m);
                if ((c & required) || sum < s.h || sum >= b + s.h)
                    continue;
                int low = sum - s.h;
                int bit = m / 2;
                for (; bit; bit /= 2) {
                    int l = sum + !!(bit & c), h = sum + !!(bit & s.f);
                    if (l / b != !!(bit & s.a) || h / b != !!(bit & d))
                        break;
                    sum = l % b + h % b;
                }
                if (bit || sum != y)
                    continue;
                for (int u = 0; u <= 1; ++u) {
                    if (top + u < 0 || top + u >= b)
                        continue;
                    Cut q{top + u, low, c, d, u, v};
                    if (q == s.mirror())
                        graph[id].odd = true;
                    int next = index(q, mask & ~(c | d), id);
                    graph[id].arcs.push_back(next);
                }
            }
        }
    }

    void record(int i, int w) {
        int mask = graph[i].quiet;
        if (mask & ~possible)
            throw std::runtime_error("new time outside census");
        if (!first.contains(mask) || first[mask].width > w)
            first[mask] = Hit{w, i};
    }
    void shortest() {
        index(start, m - 1, -1);
        int target = 1 << (std::popcount(unsigned(possible)) - 1);
        for (int i = 0; i < int(graph.size());) {
            int end = int(graph.size());
            for (; i < end; i++) {
                expand(i);
                auto &g = graph[i];
                if (g.cut == g.cut.mirror())
                    record(i, 2 * g.depth);
                if (g.odd)
                    record(i, 2 * g.depth + 1);
            }
            if (int(first.size()) == target)
                break;
        }
    }
    void print(int mask, Hit hit) {
        int i = hit.end;
        std::vector<int> word(hit.width);
        if (hit.width % 2)
            word[hit.width / 2] = graph[i].cut.h;
        while (i) {
            auto &node = graph[i];
            word[node.depth - 1] = graph[node.parent].cut.h;
            word[hit.width - node.depth] = node.cut.l;
            i = node.parent;
        }
        std::cout << "Y " << mask << ' ' << hit.width;
        for (int v : word)
            std::cout << ' ' << v;
        std::cout << '\n';
    }
    void count() {
        // Palindromic replication of each shortest word gives every
        // width >= 2*minimum. Count paths strictly below that threshold.
        int maxw = 0;
        for (auto [mask, hit] : first) {
            print(mask, hit);
            maxw = std::max(maxw, hit.width);
        }
        std::map<int, mpz_class> cur{{0, 1}};
        for (int k = 0; k < maxw; ++k) {
            std::map<int, mpz_class> next;
            std::map<std::pair<int, int>, mpz_class> counts;
            for (auto const &[id, n] : cur) {
                expand(id);
                auto &g = graph[id];
                int s = g.quiet;
                if (first.contains(s) && k < first.at(s).width) {
                    if (g.cut.mirror() == g.cut)
                        counts[{s, 2 * k}] += n;
                    if (g.odd)
                        counts[{s, 2 * k + 1}] += n;
                }
                if (k + 1 < maxw)
                    for (int j : g.arcs)
                        next[j] += n;
            }
            for (auto const &[key, num] : counts)
                std::cout << "C " << key.first << ' ' << key.second << ' ' << num << '\n';
            cur.swap(next);
        }
        std::cout << "Z " << first.size() << ' ' << graph.size() << '\n';
    }
    void run(int base, int p, int time, int times) {
        if (base < 3 || base > 1000000 || p < 2 || p > 12 || time < 1 || time >= p || times <= 0 ||
            times >= (1 << (p - 1)) || !(times & (1 << (p - 1 - time))))
            throw std::runtime_error("invalid parameters");
        b = base;
        r = p - 1;
        required = 1 << (r - time);
        possible = times;
        m = 1 << r;
        std::cout << "B " << b << ' ' << p << ' ' << time << '\n';
        shortest();
        if (first.empty())
            throw std::runtime_error("missing positive");
        count();
    }
};
} // namespace
int main() {
    int b, p, i, t;
    while (std::cin >> b) {
        if (!(std::cin >> p >> i >> t))
            return 2;
        Spectrum().run(b, p, i, t);
    }
    return std::cin.eof() ? 0 : 2;
}
