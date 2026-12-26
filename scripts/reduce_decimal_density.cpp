// Prune a valid density partition. The output requires a fresh independent
// check. "least" first computes the least nonnegative price on the input tree.
#include "decimal_image.hpp"
#include <algorithm>
#include <charconv>
#include <cstdio>
#include <iostream>
#include <stdexcept>
#include <string_view>
#include <vector>

namespace {
using namespace decimal;
using Byte = std::uint8_t;
using Count = std::uint64_t;

Index argument(std::string_view s, Index minimum, Index maximum) {
    Index n;
    auto [p, error] = std::from_chars(s.begin(), s.end(), n);
    if (error != std::errc{} || p != s.end() || n < minimum || n > maximum)
        throw std::invalid_argument("argument out of range");
    return n;
}

struct Node {
    Index start = 0;
    Byte price = 0, cap = 255, done = 255, flags = 0;
    unsigned depth() const { return flags & 31; }
    bool needed() const { return flags & 32; }
};
struct Edge {
    Index to;
    int cost;
};

class Reduce {
    const int weight, maximum;
    const Index limit;
    std::vector<Node> v;
    std::vector<Word> prefixes;
    std::vector<Index> parents;
    std::vector<std::vector<Index>> work;
    int next = 0;
    bool shape = false;
    bool unpack = false;
    Count hints = 0;

    int load(Index i, unsigned depth, Word q) {
        int x = std::getchar();
        if (x < 0 || depth > depth_limit)
            throw std::runtime_error("truncated or too deep");
        auto &a = v[i];
        a.flags = depth;
        if (shape && x > 1)
            throw std::runtime_error("invalid shape byte");
        if (shape ? x == 1 : x == 255) {
            if (shape)
                a.flags |= 32;
            if (v.size() + radix > limit)
                throw std::length_error("cell cap exceeded");
            a.start = v.size();
            prefixes.push_back(q);
            parents.push_back(i);
            v.resize(v.size() + radix);
            x = 0;
            for (Index d = !i; d < radix; ++d)
                x = std::max(x, load(a.start + d, depth + 1, q | (Word(d) << (5 * depth))));
        }
        if (unpack && !a.start) {
            // Zero omits the price. Otherwise store one plus a cap for
            // the source of a possible visit.
            if (x > maximum + 1)
                throw std::runtime_error("invalid hint");
            a.done = x ? x - 1 : 255;
            x = 0;
        }
        if (x > maximum || (!i && !a.start))
            throw std::runtime_error("invalid input tree");
        return a.price = x;
    }

    Edge edge(Index i, int bit, Index *path = nullptr) const {
        unsigned k = v[i].depth();
        Word q = prefixes[(i - 1) / radix] | (Word((i - 1) % radix) << (5 * (k - 1)));
        auto [z, match] = image(q, k, bit);
        Index j = 0;
        for (unsigned d = 0; d < k; ++d) {
            if (v[j].start)
                j = v[j].start + (z & 31);
            else if (!path)
                break;
            z >>= 5;
            if (path)
                path[d] = j;
        }
        return {j, weight * match - 1};
    }

    template<class F> void edges(F add) const {
        for (Index i = 2; i < v.size(); ++i) {
            if (v[i].start)
                continue;
            auto a = edge(i, 0), b = edge(i, 1);
            if (a.to == b.to)
                add(i, a.to, std::max(a.cost, b.cost));
            else {
                add(i, a.to, a.cost);
                add(i, b.to, b.cost);
            }
        }
    }

    // For an edge u -> v of cost w, the slack P(u)-P(v)-w is nonnegative.
    // The maximal amount to subtract at u equals the shortest distance to a
    // sink, with one additional arc u -> sink of length P(u) for every u.
    // Traverse the reverse graph by integer distance, treating parent arcs
    // implicitly. Once a vertex settles its old price is no longer needed.
    void least() {
        std::vector<Index> offset(v.size() + 1);
        Count total = 0;
        edges([&](Index i, Index to, int cost) {
            if (v[i].price < v[to].price + cost)
                throw std::runtime_error("invalid source inequality");
            ++offset[to];
            ++total;
        });
        if (total >= 4294967295ULL)
            throw std::length_error("edge limit");
        std::cerr << total << " distinct arcs before tree arcs\n";
        Index sum = 0;
        for (auto &x : offset) {
            sum += x;
            x = sum;
        }
        std::vector<Index> source(total);
        std::vector<bool> mark(total);
        edges([&](Index i, Index to, int cost) {
            Index k = --offset[to];
            source[k] = i;
            mark[k] = cost >= 0;
        });
        std::vector<Byte> distance(v.size());
        for (Index i = 0; i < v.size(); ++i)
            distance[i] = v[i].price;
        distance[1] = 255; // unused zero child at the root
        std::vector<Index> stack;
        for (int d = 0; d <= maximum; ++d) {
            auto relax = [&](Index to, int price) {
                if (distance[to] == 255)
                    return;
                int candidate = v[to].price - price;
                if (candidate < d)
                    throw std::logic_error("negative slack");
                if (candidate < distance[to]) {
                    distance[to] = candidate;
                    if (candidate == d)
                        stack.push_back(to);
                }
            };
            for (Index i = 0; i < v.size(); ++i) {
                if (distance[i] != d)
                    continue;
                stack.push_back(i);
                while (!stack.empty()) {
                    Index u = stack.back();
                    stack.pop_back();
                    distance[u] = 255;
                    int price = v[u].price -= d;
                    if (u)
                        relax(parents[(u - 1) / radix], price);
                    for (Index j = offset[u]; j < offset[u + 1]; ++j)
                        relax(source[j], price + weight * mark[j] - 1);
                }
            }
        }
    }

    void demand(Index i, int cap) {
        auto &a = v[i];
        if (cap >= a.cap)
            return;
        if (cap < a.price)
            throw std::logic_error("infeasible cap");
        a.cap = cap;
        work[cap].push_back(i);
        next = std::min(next, cap);
    }

    void split(Index i) {
        auto &a = v[i];
        if (a.needed())
            return;
        if (!a.start)
            throw std::logic_error("no refinement");
        a.flags |= 32;
        for (int j = !i; j < radix; ++j)
            demand(a.start + j, a.cap);
    }

    void reduce(Index i) {
        auto &a = v[i];
        if (a.needed()) {
            for (int j = !i; j < radix; ++j)
                demand(a.start + j, a.cap);
            return;
        }
        if (shape) {
            // Greatest feasible caps on a prescribed partition. Start at
            // C everywhere and propagate the two upper bounds until stable.
            for (int e : {0, 1}) {
                auto z = edge(i, e);
                if (a.cap - z.cost < maximum)
                    demand(z.to, a.cap - z.cost);
            }
            return;
        }
        Index path[2][depth_limit];
        int cap[2];
        for (int e : {0, 1}) {
            auto z = edge(i, e, path[e]);
            cap[e] = a.cap - z.cost;
            if (v[z.to].price > cap[e]) {
                split(i);
                return;
            }
        }
        for (int e : {0, 1}) {
            if (cap[e] >= maximum)
                continue;
            for (unsigned d = 0; d < a.depth(); ++d) {
                Index j = path[e][d];
                if (v[j].cap <= cap[e])
                    break;
                if (v[j].price <= cap[e]) {
                    demand(j, cap[e]);
                    break;
                }
                split(j);
            }
        }
    }

    // Store prices only at leaves with a negative edge length 1-weight.
    // All other caps can be recovered by a single integer-distance sweep.
    void pack(Index i) {
        auto &a = v[i];
        int byte = 255;
        if (!a.start) {
            bool match = edge(i, 0).cost >= 0 || edge(i, 1).cost >= 0;
            hints += match;
            byte = match ? a.price + 1 : 0;
        }
        if (std::putchar(byte) == EOF)
            throw std::runtime_error("write failure");
        if (a.start)
            for (Index j = !i; j < radix; ++j)
                pack(a.start + j);
    }

    void seed() {
        for (Index i = 0; i < v.size(); ++i) {
            auto &a = v[i];
            if (a.start)
                a.flags |= 32;
            a.cap = maximum;
        }
        for (Index i = 2; i < v.size(); ++i) {
            auto &a = v[i];
            if (a.done == 255)
                continue;
            ++hints;
            int seed = a.done;
            a.done = 255;
            if (seed < maximum)
                demand(i, seed);
            for (int bit = 0; bit < 2; ++bit) {
                auto e = edge(i, bit);
                if (e.cost > 0)
                    demand(e.to, seed - e.cost);
            }
        }
        std::cerr << hints << " hints\n";
    }

    Count emit(Index i) {
        const auto &a = v[i];
        if (a.cap > maximum)
            throw std::logic_error("unset price");
        if (std::putchar(a.needed() ? 255 : a.cap) == EOF)
            throw std::runtime_error("write failure");
        if (!a.needed())
            return 1;
        Count leaves = 0;
        for (int j = !i; j < radix; ++j)
            leaves += emit(a.start + j);
        return leaves;
    }

public:
    Reduce(int w, Index n) : weight(w), maximum(11 * w - 18), limit(n) {
        v.reserve(limit);
        parents.reserve(limit / radix + 1);
        prefixes.reserve(limit / radix + 1);
        v.resize(1);
    }

    void run(std::string_view mode) {
        unpack = mode == "unpack";
        shape = mode == "inflate";
        if (!shape && !unpack && mode != "pack" && mode != "least" && mode != "prune")
            throw std::invalid_argument("invalid reduction mode");
        load(0, 0, 0);
        if (std::getchar() != EOF || std::ferror(stdin))
            throw std::runtime_error("input length");
        if (mode == "pack") {
            pack(0);
            if (std::fflush(stdout))
                throw std::runtime_error("flush failure");
            std::cerr << hints << " hints\n";
            return;
        }
        if (mode == "least")
            least();
        std::cerr << v.size() << " cells\n";
        work.resize(maximum + 1);
        if (unpack) {
            seed();
            shape = true;
        } else {
            demand(0, maximum);
            split(0);
        }
        while (next <= maximum) {
            if (work[next].empty()) {
                ++next;
                continue;
            }
            auto i = work[next].back();
            work[next].pop_back();
            auto &a = v[i];
            if (a.done > a.cap) {
                a.done = a.cap;
                reduce(i);
            }
        }
        Count leaves = emit(0);
        if (std::fflush(stdout))
            throw std::runtime_error("flush failure");
        std::cerr << leaves << " leaves\n";
    }
};
} // namespace

int main(int argc, char **argv) try {
    if (argc != 4)
        throw std::invalid_argument("usage: reduce_decimal_density WEIGHT MAX_CELLS least|prune|inflate|pack|unpack < old > new");
    Reduce r(argument(argv[1], 3, 24), argument(argv[2], 20, 4200000000u));
    r.run(argv[3]);
} catch (const std::exception &e) {
    std::cerr << e.what() << '\n';
    return 1;
}
