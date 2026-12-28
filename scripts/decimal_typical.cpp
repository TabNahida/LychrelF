// Integer certificates for the abundance of decimal palindrome-free bands.
// Read one growth prefix, an anchor and its two collars per line. Build a
// component one time layer at a time. No floating point spectral tests.
// See docs/decimal-typical.md and the independent digit checker.
#include <algorithm>
#include <array>
#include <bit>
#include <cstdint>
#include <cstdio>
#include <fstream>
#include <iostream>
#include <limits>
#include <stdexcept>
#include <string>
#include <utility>
#include <vector>

namespace {
using Key = std::uint64_t;
using Id = std::uint32_t;
constexpr Id NONE = std::numeric_limits<Id>::max();
constexpr Key SCALE = Key(1) << 40;
void check(bool ok, const char *why) {
    if (!ok)
        throw std::runtime_error(why);
}

// An arc is labelled by its earlier sum q. Pack the destination above q.
Id arc(Id to, unsigned q) { return 32 * to + q; }
Id dest(Id a) { return a / 32; }
unsigned label(Id a) { return a % 32; }
unsigned weight(Id a) { return 1 + std::min(label(a), 18 - label(a)); }

struct Move {
    unsigned q, tag;
};
using Table = std::array<std::array<std::vector<Move>, 19>, 26>;
struct Steps {
    Table next, prev;
    Steps() {
        for (unsigned t = 0; t < 26; ++t)
            for (unsigned q = 0; q <= 18; ++q)
                for (unsigned b : {0, 1}) {
                    // With a shift only the outgoing high carry matters. The
                    // two guesses give the same transition except at q=9.
                    if (t >= 4 && q != 9 && b)
                        continue;
                    const unsigned bit = (q + b) / 10, c = q + t % 2;
                    int h = (q + b) % 10;
                    if (t < 4 && bit != t / 2)
                        continue;
                    if (t >= 4)
                        h = int((t - 4) / 2) - 1 + int(bit);
                    if (h < 0 || h > 9)
                        continue;
                    const unsigned y = h + c % 10;
                    const unsigned u = (t < 4 ? 2 * b : 4 + 2 * (q + 1 - 10 * bit)) + c / 10;
                    next[t][y].push_back({q, u});
                    prev[u][y].push_back({q, t});
                }
    }
};

struct Graph {
    std::vector<Key> key;
    std::vector<Id> off, edges;
    Id root = 0;
    std::size_t size() const { return off.size() - 1; }
    Graph transpose() const {
        Graph b;
        b.off.resize(off.size());
        b.edges.resize(edges.size());
        for (Id a : edges)
            ++b.off[dest(a) + 1];
        for (std::size_t i = 1; i < off.size(); ++i)
            b.off[i] += b.off[i - 1];
        auto head = b.off;
        for (Id i = 0; i < size(); ++i)
            for (Id j = off[i]; j < off[i + 1]; ++j) {
                const Id a = edges[j];
                b.edges[head[dest(a)]++] = arc(i, label(a));
            }
        return b;
    }
};

// Follow the product implicitly. A closed path at the chosen tag must
// project to a closed path in the suffix component. Only the intersection
// reachable from and returning to the new anchor needs explicit storage.
Graph prepend(const Steps &steps, const Graph &a, unsigned tag) {
    const Id first = tag < 4 ? 0 : 4, b = tag < 4 ? 4 : 22;
    check(a.size() <= NONE / b, "temporary index overflow");
    const Id seed = a.root * b + (tag - first);
    std::vector<unsigned char> seen(b * a.size());
    auto walk = [&](const Graph &g, const Table &moves, unsigned char pass) {
        std::vector<Id> pending{seed};
        seen[seed] = pass;
        for (std::size_t cursor = 0; cursor < pending.size(); ++cursor) {
            const auto i = pending[cursor] / b, t = first + pending[cursor] % b;
            for (Id j = g.off[i]; j < g.off[i + 1]; ++j) {
                const Id e = g.edges[j];
                for (auto m : moves[t][label(e)]) {
                    const auto v = dest(e) * b + (m.tag - first);
                    if (seen[v] == pass - 1) {
                        seen[v] = pass;
                        pending.push_back(v);
                    }
                }
            }
        }
    };
    walk(a, steps.next, 1);
    walk(a.transpose(), steps.prev, 2);
    Graph out;
    std::vector<Id> index(seen.size(), NONE);
    for (std::size_t k = 0; k < seen.size(); ++k)
        if (seen[k] == 2) {
            check(out.key.size() <= NONE / 32, "packed destination overflow");
            index[k] = Id(out.key.size());
            out.key.push_back(a.key[k / b] * 32 + first + k % b);
        }
    out.root = index[seed];
    for (std::size_t k = 0; k < seen.size(); ++k)
        if (seen[k] == 2) {
            const auto i = k / b, t = first + k % b;
            out.off.push_back(Id(out.edges.size()));
            for (Id j = a.off[i]; j < a.off[i + 1]; ++j) {
                const Id e = a.edges[j];
                for (auto m : steps.next[t][label(e)]) {
                    const auto v = index[dest(e) * b + (m.tag - first)];
                    if (v != NONE)
                        out.edges.push_back(arc(v, m.q));
                }
            }
            check(out.edges.size() < NONE, "arc count overflow");
        }
    out.off.push_back(Id(out.edges.size()));
    return out;
}

// Exact positive subeigenvector. A damped power iteration is merely a
// way of finding it. Acceptance checks 4 A x >= 73 x in every row.
std::pair<std::vector<Key>, int> certify(const Graph &g) {
    const auto n = g.size();
    std::vector<Key> x(n, SCALE), y(n);
    for (Id i = 0; i < n; ++i)
        check(g.off[i + 1] - g.off[i] <= (1u << 17), "integer accumulation bound");
    for (int round = 0; round < 500; ++round) {
        bool ok = true;
        Key top = 0;
        for (Id i = 0; i < n; ++i) {
            Key sum = 0;
            for (Id j = g.off[i]; j < g.off[i + 1]; ++j) {
                const Id a = g.edges[j];
                sum += weight(a) * x[dest(a)];
            }
            if (4 * sum < 73 * x[i])
                ok = false;
            y[i] = sum + 4 * x[i];
            top = std::max(top, y[i]);
        }
        if (ok)
            return {std::move(x), round};
        // Keep x <= 2^40. Up to 2^17 arcs with weight <=10 per row.
        const int shift = std::max(0, int(std::bit_width(top)) - 40);
        for (Id i = 0; i < n; ++i)
            x[i] = 1 + (y[i] >> shift);
    }
    throw std::runtime_error("no positive vector certified");
}

std::vector<Id> return_lengths(const Graph &g) {
    Graph back = g.transpose();
    std::vector<Id> d(g.size(), NONE), frontier{g.root};
    d[g.root] = 0;
    for (std::size_t i = 0; i < frontier.size(); ++i) {
        const auto u = frontier[i];
        for (Id j = back.off[u]; j < back.off[u + 1]; ++j) {
            const auto v = dest(back.edges[j]);
            if (d[v] == NONE) {
                d[v] = d[u] + 1;
                frontier.push_back(v);
            }
        }
    }
    check(frontier.size() == g.size(), "no return path");
    return d;
}

void write64(std::ostream &f, Key x) {
    char data[8];
    for (unsigned i = 0; i < 8; i++)
        data[i] = char((x >> (8 * i)) & 255);
    f.write(data, 8);
}

void prove(const Steps &steps, const std::string &g, const std::string &w,
           const std::string &file) {
    check(!g.empty() && g.size() == w.size() && g.size() <= 12, "invalid length");
    Graph a{{0}, {0, 1}, {arc(0, 9)}, 0};
    for (std::size_t i = g.size(); i-- > 0;) {
        const unsigned t = w[i] - 'A';
        check(t < 26 && g[i] == (t < 4 ? '0' : '1'), "invalid anchor tag");
        a = prepend(steps, a, t);
    }
    auto [v, rounds] = certify(a);
    const auto d = return_lengths(a);
    const auto max_d = *std::max_element(d.begin(), d.end());
    check(max_d < 65536, "distance too large");
    if (!file.empty()) {
        std::ofstream out(file, std::ios::binary);
        for (Id i = 0; i < a.size(); ++i) {
            write64(out, a.key[i]);
            write64(out, (Key(d[i]) << 48) + v[i]);
        }
        out.close();
        check(bool(out), "cannot write witness");
    }
    std::cout << g << " " << w << " " << a.size() << " " << a.edges.size() << " " << rounds << " "
              << max_d << " " << v[a.root] << " " << *std::max_element(v.begin(), v.end())
              << std::endl;
}

// Follow the three pairs just outside one end of a maximal interval.
// d[0] is in the interval. Reverse the coordinate at the other end.
// On growth each end is charged 1 for the single shared lost pair.
// On a flat step charge 2 at an end if it loses a pair.
constexpr int FRAMES = 18 * 19 * 19;
struct Front {
    int next, cost;
};
Front change(int id, int bit, int carry) {
    int d[] = {18, id % 18, id / 18 % 19, id / (18 * 19)};
    int lo[4], hi[4];
    for (int j = 3; j >= 0; --j) {
        lo[j] = (d[j] + carry) % 10;
        carry = (d[j] + carry) / 10;
    }
    carry = 1;
    for (int j = 0; j < 4; ++j) {
        hi[j] = (d[j] + carry) % 10;
        carry = (d[j] + carry) / 10;
    }
    int lost = bit || lo[0] != 9;
    auto pair = [&](int i) { return lo[i - lost] + hi[i - lost + bit]; };
    check(pair(1) < 18, "front should stop before a nonmaximal pair");
    return {pair(1) + 18 * (pair(2) + 19 * pair(3)), bit ? 1 : 2 * lost};
}

void fronts(bool print) {
    struct Arc {
        int u, v, c;
    };
    std::vector<Arc> edges;
    for (int q = 1; q <= 18; ++q) {
        for (int inner : {0, 1}) {
            int bit = (q + inner) / 10, next = q % 10 + (bit ? 1 : q + inner);
            if (inner && q >= 10)
                continue;
            for (int j = 0; j < FRAMES; ++j)
                for (int c : {0, 1}) {
                    auto [k, w] = change(j, bit, c);
                    edges.push_back({(q - 1) * FRAMES + j, (next - 1) * FRAMES + k, 61 * w - 45});
                }
        }
    }
    std::vector<int> x(18 * FRAMES);
    for (int i = 0; i < 200; ++i) {
        auto y = x;
        for (auto [u, v, c] : edges)
            y[v] = std::max(y[v], x[u] + c);
        if (y == x) {
            std::cout << x.size() << " " << edges.size() << " " << i << " "
                      << *std::max_element(x.begin(), x.end()) << '\n';
            if (print) {
                for (auto n : x)
                    std::cout << n << " ";
                std::cout << '\n';
            }
            return;
        }
        x.swap(y);
    }
    throw std::runtime_error("front potential did not close");
}
} // namespace

int main(int argc, char **argv) {
    try {
        if (argc == 2 && std::string(argv[1]) == "--front") {
            fronts(true);
            return 0;
        }
        const bool emit = argc == 3 && std::string(argv[1]) == "--emit";
        check(argc == 1 || emit, "use --front or [--emit file] and read growth anchor on stdin");
        Steps steps;
        std::string g, w;
        int rows = 0;
        while (std::cin >> g) {
            check(bool(std::cin >> w), "missing anchor");
            check(!emit || rows == 0, "export one anchor at a time");
            prove(steps, g, w, emit ? argv[2] : "");
            ++rows;
        }
        check(rows > 0 && std::cin.eof(), "expected at least one growth prefix and anchor");
    } catch (const std::exception &e) {
        std::cerr << e.what() << '\n';
        return 1;
    }
}
