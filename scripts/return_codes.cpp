// Extract useful radial cuts, then look for two closed walks with
// different first high AND low digits. The emitted labels are checked
// independently, without the large search graph, in return_codes.py.
#include "return_cuts.hpp"
#include <tuple>

namespace {
using namespace lychrel::returns;
struct Arc {
    int to;
    I high, low;
    auto operator<=>(const Arc &) const = default;
};
using Walk = std::vector<Arc>;

struct Graph {
    std::vector<Walk> out;
    std::vector<std::vector<int>> parents;
    std::vector<I> terminal;
    int edges = 0, collisions = 0;

    void build(I base, const std::string &pattern, bool audit, I cap) {
        Search s(pattern);
        auto &left = s.left;
        auto &right = s.right;
        auto &in = s.forward;
        auto &back = s.reverse;
        in.radix(base);
        back.radix(base);
        left.clear(in.choices);
        right.clear(in.choices);
        middles(s.digits, base - 1, in.p, in.g, audit);
        for (I d : s.digits)
            right.add(in.stable(d), none);
        for (Edge e : in.edges(0, true, audit))
            left.add(e.to, none);
        // Once one side is complete, continue the other only at compatible
        // records. Every successful path lies entirely in the intersection.
        while (left.pending() || right.pending()) {
            if (I(left.keys.size() + right.keys.size()) > cap)
                throw std::runtime_error("useful graph limit, no conclusion");
            if (!right.pending() || (left.pending() && left.head <= right.head)) {
                Key k = left.keys[left.head++];
                if (!right.pending() && right.match(k, true) == none)
                    continue;
                for (auto e : in.edges(k, false, audit))
                    left.add(e.to, none);
            } else {
                Key k = right.keys[right.head++];
                if (!left.pending() && left.match(k, false) == none)
                    continue;
                for (Key y : back.edges(k, audit))
                    right.add(y, none);
            }
        }
        std::vector<Key> cuts;
        for (Key k : left.keys)
            if (right.match(k, true) != none)
                cuts.push_back(k);
        if (cuts.empty())
            throw std::runtime_error("empty language");
        // Vertex zero is the separate exterior. All other vertices have
        // singleton masks and are ordered by the full packed cut.
        std::sort(cuts.begin(), cuts.end());
        auto id = [&](Key k) {
            auto it = std::lower_bound(cuts.begin(), cuts.end(), k);
            return it == cuts.end() || *it != k ? 0 : 1 + int(it - cuts.begin());
        };
        out.resize(cuts.size() + 1);
        parents.resize(out.size());
        terminal.resize(out.size());
        for (I d : s.digits)
            if (int t = id(in.stable(d)))
                terminal[t] = d;
        for (int x = 0; x < int(out.size()); ++x) {
            auto &v = out[x];
            for (auto e : in.edges(x ? cuts[x - 1] : 0, !x, audit)) {
                if (int t = id(e.to))
                    v.push_back({t, e.high, e.low});
            }
            std::sort(v.begin(), v.end());
            v.erase(std::unique(v.begin(), v.end()), v.end());
            for (auto a : v) {
                ++edges;
                parents[a.to].push_back(x);
                for (auto b : v)
                    if (a.to < b.to && a.high == b.high && a.low == b.low)
                        ++collisions;
            }
        }
    }

    // Distance to one vertex, or to the set of terminals when goal=-1.
    std::vector<int> distance(int goal) const {
        std::vector<int> d(out.size(), -1), q;
        if (goal >= 0) {
            d[goal] = 0;
            q.push_back(goal);
        } else {
            for (int i = 1; i < int(out.size()); ++i)
                if (terminal[i]) {
                    d[i] = 0;
                    q.push_back(i);
                }
        }
        for (size_t i = 0; i < q.size(); ++i)
            for (int x : parents[q[i]])
                if (d[x] < 0) {
                    d[x] = d[q[i]] + 1;
                    q.push_back(x);
                }
        return d;
    }

    void tail(Walk &path, int x, const std::vector<int> &d) const {
        while (d[x]) {
            auto i =
                std::find_if(out[x].begin(), out[x].end(), [&](Arc a) { return d[a.to] + 1 == d[x]; });
            if (i == out[x].end())
                throw std::logic_error("no continuation");
            path.push_back(*i);
            x = i->to;
        }
    }

    void codes() const {
        auto exit = distance(-1);
        if (*std::min_element(exit.begin(), exit.end()) < 0)
            throw std::logic_error("unused cut");
        // Minimize the sum of the two loop lengths. Break ties by the
        // combined entry and exit length, and then by the packed labels.
        std::tuple<int, int, int, Arc, Arc> best{std::numeric_limits<int>::max(), 0, 0, {}, {}};
        for (int x = 1; x < int(out.size()); ++x) {
            if (out[x].size() < 2 || terminal[x])
                continue;
            auto d = distance(x);
            for (auto a : out[x])
                for (auto b : out[x]) {
                    if (a.high >= b.high || a.low == b.low || d[a.to] < 0 || d[b.to] < 0)
                        continue;
                    best = std::min(best, {2 + d[a.to] + d[b.to], d[0] + exit[x], x, a, b});
                }
        }
        std::cout << "G " << out.size() - 1 << " " << edges << " " << collisions << " " << exit[0];
        for (I d : terminal)
            if (d)
                std::cout << " " << d;
        std::cout << "\n";
        auto [total, length, x, a, b] = best;
        if (!x)
            return;
        auto d = distance(x);
        Walk prefix, first{a}, second{b}, suffix;
        tail(prefix, 0, d);
        tail(first, a.to, d);
        tail(second, b.to, d);
        tail(suffix, x, exit);
        if (first.size() > second.size())
            first.swap(second);
        std::cout << "C " << x << " " << terminal[suffix.back().to] << "\n";
        auto emit = [](const char *label, const Walk &w) {
            std::cout << label;
            for (auto a : w)
                std::cout << " " << a.high << " " << a.low;
            std::cout << "\n";
        };
        emit("P", prefix);
        emit("A", first);
        emit("B", second);
        emit("S", suffix);
    }
};
} // namespace

int main(int argc, char **argv) try {
    if (argc != 5 || (std::string(argv[1]) != "interval" && std::string(argv[1]) != "packed"))
        throw std::invalid_argument("usage: return_codes interval|packed BASE WORD LIMIT");
    long long cap = std::stoll(argv[4]);
    if (cap < 1 || cap > 200000000)
        throw std::invalid_argument("limit");
    Graph graph;
    graph.build(std::stoll(argv[2]), argv[3], std::string(argv[1]) == "packed", cap);
    graph.codes();
} catch (const std::exception &e) {
    std::cerr << e.what() << std::endl;
    return 1;
}
