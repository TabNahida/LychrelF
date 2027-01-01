// A nine-addition transducer for decimal inputs that meet two copies of
// T^9(196). Only a sufficient sublanguage is needed. An independent checker
// verifies the proposed graph, all inequalities and a witness per centre.
#include <algorithm>
#include <cstdint>
#include <gmpxx.h>
#include <iostream>
#include <map>
#include <set>
#include <stdexcept>
#include <utility>
#include <vector>

namespace {
using Mode = std::uint64_t;
using States = std::set<Mode>;
using Row = std::map<int, States>;
using Edges = std::vector<std::pair<int, int>>;
using Vector = std::vector<mpz_class>;
constexpr int steps = 9;

int splits(int q) {
    return std::min(q + 1, 19 - q);
}

// Six bits per layer, least significant layer first. Store the low carry,
// required high carry, and an optional high digit delayed by width growth.
void edges(Mode x, Mode y, int i, int sum, States &out) {
    const int a = x & 1, b = (x >> 1) & 1;
    const int pending = int((x >> 2) & 15) - 1;
    const int lo = (sum + a) % 10;
    for (int k = 0; k <= 1; ++k) {
        if ((sum + k) / 10 != b)
            continue;
        const int top = (sum + k) % 10;
        const int hi = pending < 0 ? top : pending;
        int field = (sum + a) / 10 + 2 * k;
        if (pending >= 0)
            field += 4 * (1 + top);
        const Mode next = y | (Mode(field) << (6 * i));
        if (i + 1 < steps)
            edges(x >> 6, next, i + 1, lo + hi, out);
        else if (lo + hi == 0)
            out.insert(next);
    }
}

// Exact evaluation on an empty middle or a single digit. The width grows
// by at most one in each layer, even when the carried digit is zero.
bool finish(Mode x, int w, int width) {
    std::uint64_t z = w, base = width ? 10 : 1;
    for (int i = 0; i < steps; ++i, x >>= 6) {
        std::uint64_t v = z, r = 0;
        for (int j = 0; j < width; ++j, v /= 10)
            r = 10 * r + v % 10;
        z += r + (x & 1);
        if (z / base != ((x >> 1) & 1))
            return false;
        z %= base;
        const int pending = int((x >> 2) & 15) - 1;
        if (pending >= 0) {
            z += base * pending;
            base *= 10;
            ++width;
        }
    }
    return z == 0;
}

struct Graph {
    int parity;
    std::map<Mode, Row> raw;
    States live;
    std::map<Mode, int> centres;
    std::vector<States> nodes;
    std::vector<Edges> adj;

    explicit Graph(int bit) : parity(bit) {
        // These two modes are the verified interfaces after eight pairs.
        const Mode root = bit ? 1143976384281026ULL : 1143976384281064ULL;
        explore(root);
        determinize(root);
    }

    void explore(Mode root) {
        std::map<Mode, States> prev;
        std::vector<Mode> queue{root};
        States seen{root};
        for (std::size_t i = 0; i < queue.size(); ++i) {
            const auto x = queue[i];
            for (int j = 0; j < (parity ? 10 : 1); ++j) {
                if (finish(x, j, parity)) {
                    centres.emplace(x, j);
                    break;
                }
            }
            for (int q = 0; q <= 18; ++q) {
                States ys;
                edges(x, 0, 0, q, ys);
                for (Mode y : ys) {
                    prev[y].insert(x);
                    if (seen.insert(y).second)
                        queue.push_back(y);
                }
                if (!ys.empty())
                    raw[x].emplace(q, std::move(ys));
            }
        }
        queue.clear();
        for (const auto &[x, digit] : centres) {
            live.insert(x);
            queue.push_back(x);
        }
        for (std::size_t i = 0; i < queue.size(); ++i) {
            for (Mode x : prev[queue[i]])
                if (live.insert(x).second)
                    queue.push_back(x);
        }
    }

    void determinize(Mode root) {
        if (!live.contains(root))
            throw std::runtime_error("unreachable centre");
        std::map<States, int> indices;
        auto index = [&](const States &s) {
            auto [entry, added] = indices.emplace(s, int(nodes.size()));
            if (added)
                nodes.push_back(s);
            return entry->second;
        };
        index({root});
        for (std::size_t i = 0; i < nodes.size(); ++i) {
            Row children;
            for (Mode x : nodes[i]) {
                for (const auto &[q, ys] : raw[x])
                    for (Mode y : ys)
                        if (live.contains(y))
                            children[q].insert(y);
            }
            Edges row;
            for (const auto &[q, ys] : children)
                row.emplace_back(q, index(ys));
            adj.push_back(std::move(row));
        }
    }

    std::pair<Mode, int> centre(const States &s) const {
        for (Mode x : s) {
            auto it = centres.find(x);
            if (it != centres.end())
                return *it;
        }
        return {0, -1};
    }

    Vector multiply(const Vector &v) const {
        Vector w(nodes.size());
        for (std::size_t i = 0; i < nodes.size(); ++i)
            for (const auto &[q, j] : adj[i])
                w[i] += splits(q) * v[j];
        return w;
    }

    void emit() const {
        Vector v(nodes.size(), 1), seed(nodes.size());
        for (std::size_t i = 0; i < nodes.size(); ++i)
            seed[i] = int(centre(nodes[i]).second >= 0);
        for (int j = 0; j < (parity ? 14 : 21); ++j)
            seed = multiply(seed);

        // Integer power iteration only proposes the vector. Its proof
        // consists of two componentwise comparisons, with no rounding.
        for (int j = 0; j < 400; ++j)
            v = multiply(v);
        std::size_t k = 0;
        for (std::size_t i = 0; i < nodes.size(); ++i)
            if (seed[i] * v[k] < seed[k] * v[i])
                k = i;
        const mpz_class scale = v[k];
        for (auto &z : v)
            z = z * seed[k] / scale;
        const auto next = multiply(v);
        std::cout << parity << ' ' << nodes.size() << '\n';
        for (std::size_t i = 0; i < nodes.size(); ++i) {
            if (v[i] <= 0 || v[i] > seed[i] ||
                (parity ? 1623 : 17) * v[i] > (parity ? 100 : 1) * next[i])
                throw std::runtime_error("invalid lower vector");
            const auto [mode, digit] = centre(nodes[i]);
            std::cout << v[i] << ' ' << mode << ' ' << digit << ' ' << nodes[i].size();
            for (Mode x : nodes[i])
                std::cout << ' ' << x;
            for (const auto &[q, j] : adj[i])
                std::cout << ' ' << q << ' ' << j;
            std::cout << '\n';
        }
    }
};
} // namespace

int main() {
    try {
        for (int parity : {0, 1})
            Graph(parity).emit();
        return std::cout ? 0 : 1;
    } catch (const std::exception &e) {
        std::cerr << e.what() << '\n';
        return 2;
    }
}
