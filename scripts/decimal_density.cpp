// Raise the weight of a decimal palindrome in a uniform price inequality.
// The output is an untrusted candidate. Always use the separate audit program.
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

// The debt of a prefix is C+1 minus its price. Raising it imposes a lower
// bound on every child, or on both possible output prefixes at a leaf.
// Short destinations can later split. Never cache through such a split.
struct Cell {
    Index first = 0, second = 0;
    Byte depth = 0, known = 0, live = 0, flags = 0;

    bool branch() const { return flags & 4; }
    bool active() const { return flags & 8; }
    // While a debt is tentative, the second edge slot stores a lowlink.
    bool pending() const { return known < live; }
    Index child(Index j) const { return first + j; }
};
struct Edge {
    Index to;
    bool match;
};
struct Change {
    Index id, low;
    Byte debt;
    bool leaf;
};
struct Frame {
    Index id, slot;
    std::size_t before;
};

class Prices {
    const int weight, maximum;
    const Index limit;
    std::vector<Cell> cells;
    std::vector<Word> prefixes;
    std::vector<Change> undo;
    std::vector<Frame> stack;
    Count probes = 0, conflicts = 0;

    Word word(Index i) const {
        if (!i)
            return 0;
        Word d = (i - 1) % radix;
        return prefixes[(i - 1) / radix] | (d << (5 * (cells[i].depth - 1)));
    }

    void split(Index i) {
        auto &x = cells[i];
        if (x.branch())
            return;
        if (x.depth == depth_limit || cells.size() + radix > limit)
            throw std::length_error("depth or cell cap exceeded");
        if (x.active())
            throw std::logic_error("active split");
        prefixes.push_back(word(i));
        x.flags = 4;
        x.first = cells.size();
        Cell start{0, x.pending() ? x.second : 0, Byte(x.depth + 1), x.known, x.live, 0};
        cells.resize(cells.size() + radix, start);
        if (prefixes.size() % 5000000 == 0)
            std::cerr << prefixes.size() << " branches, " << probes << " probes, "
                      << conflicts << " refinements\n";
    }

    Edge move(Index i, unsigned bit, bool refresh = false) {
        auto &x = cells[i];
        Index &slot = bit ? x.second : x.first;
        bool cache = !bit || !x.pending();
        if (!refresh && cache && slot &&
            (!cells[slot].branch() || cells[slot].depth >= x.depth))
            return {slot, bool(x.flags & (1u << bit))};
        auto [z, match] = image(word(i), x.depth, bit);
        Index j = 0;
        for (int k = 0; k < x.depth && cells[j].branch(); ++k) {
            j = cells[j].child(z & 31);
            z >>= 5;
        }
        if (cache) {
            slot = j;
            x.flags = (x.flags & ~(1u << bit)) | (unsigned(match) << bit);
        }
        return {j, match};
    }

    // A depth-first attempt is transactional. Once an entire strongly
    // connected component closes, its debts can stay even if a caller fails.
    void enter(Index i, int debt) {
        auto &x = cells[i];
        if (stack.size() >= limit)
            throw std::length_error("stack limit");
        undo.push_back({i, x.pending() ? x.second : 0, x.live, !x.branch()});
        x.flags |= 8;
        x.live = debt;
        x.second = stack.size();
        stack.push_back({i, 0, undo.size() - 1});
    }

    void reset(Index i, Byte old, Index low, bool deep) {
        auto &x = cells[i];
        x.live = std::max(old, x.known);
        x.second = x.pending() ? low : 0;
        if (deep && x.branch())
            for (int j = 0; j < radix; ++j)
                reset(x.child(j), old, low, true);
    }

    void seal(Index i, bool deep) {
        auto &x = cells[i];
        x.known = x.live;
        x.second = 0;
        if (deep && x.branch())
            for (int j = 0; j < radix; ++j)
                seal(x.child(j), true);
    }

    // A positive cycle or an excessive debt makes a coarse prefix suspect.
    // Undo only as far as the first shallowest involved leaf, then refine.
    void refine(Index back) {
        ++conflicts;
        auto at = stack.size();
        if (back) {
            while (at && stack[at - 1].id != back)
                --at;
            if (!at)
                throw std::logic_error("missing back edge");
        }
        auto start = back ? at - 1 : 0;
        int level = depth_limit;
        std::size_t best = stack.size();
        for (std::size_t i = start; i < stack.size(); ++i) {
            const auto &x = cells[stack[i].id];
            if (!x.branch() && x.depth < level) {
                level = x.depth;
                best = i;
            }
        }
        if (best == stack.size())
            throw std::length_error("unresolved cycle");
        while (undo.size() > stack[best].before) {
            auto r = undo.back();
            undo.pop_back();
            reset(r.id, r.debt, r.low, r.leaf);
        }
        for (auto j = best; j < stack.size(); ++j) {
            auto i = stack[j].id;
            cells[i].flags &= ~8;
            if (cells[i].depth == level)
                split(i);
        }
        stack.resize(best);
        if (best)
            --stack.back().slot;
    }

    void demand(Index i, int t) {
        stack.clear();
        undo.clear();
        enter(i, t);
        while (!stack.empty()) {
            ++probes;
            auto &p = stack.back();
            auto &x = cells[p.id];
            Index k = p.slot++;
            if (k >= (x.branch() ? radix : 2)) {
                if (x.second >= stack.size() - 1) {
                    while (undo.size() > p.before) {
                        auto r = undo.back();
                        undo.pop_back();
                        seal(r.id, r.leaf);
                    }
                } else {
                    auto &parent = cells[stack[stack.size() - 2].id];
                    parent.second = std::min(parent.second, x.second);
                }
                x.flags &= ~8;
                stack.pop_back();
                continue;
            }
            int needed = x.live;
            Index to;
            if (x.branch()) {
                to = x.child(k);
            } else {
                auto edge = move(p.id, k);
                to = edge.to;
                needed += weight * edge.match - 1;
            }
            auto &dest = cells[to];
            if (needed <= dest.known)
                continue;
            if (needed <= dest.live)
                x.second = std::min(x.second, dest.second);
            else if (dest.active())
                refine(to);
            else if (needed > maximum + 1)
                refine(0);
            else
                enter(to, needed);
        }
    }

    // Start from a previous partition, proposing a uniform increment of 11
    // in the price. No inequality about that old partition is assumed.
    Byte anchor(int price) const {
        if (price < 0 || price > 254)
            throw std::runtime_error("invalid starting price");
        return 1 + std::max(0, maximum - price - 11);
    }

    Byte read(Index i, bool text) {
        auto &x = cells[i];
        if (!text) {
            int c = std::getchar();
            if (c != 255) {
                if (!i)
                    throw std::runtime_error("missing root");
                return x.live = x.known = anchor(c);
            }
            split(i);
        }
        if (!x.branch()) {
            if (!x.live)
                throw std::runtime_error("missing prefix");
            return x.live;
        }
        Byte v = maximum + 1;
        for (Index d = !i; d < radix; ++d)
            v = std::min(v, read(x.child(d), text));
        return x.live = x.known = v;
    }

    void load(bool text) {
        if (text) {
            // Original seventh.txt uses k, big-endian base-19 index, price.
            int k, price;
            Count code;
            while (std::cin >> k >> code >> price) {
                if (k < 1 || k > 15)
                    throw std::runtime_error("text depth");
                Index q[15];
                for (int j = k - 1; j >= 0; --j) {
                    q[j] = code % radix;
                    code /= radix;
                }
                if (!q[0] || code)
                    throw std::runtime_error("text index");
                Index i = 0;
                for (int j = 0; j < k; ++j) {
                    if (cells[i].live)
                        throw std::runtime_error("prefix overlap");
                    split(i);
                    i = cells[i].child(q[j]);
                }
                if (cells[i].branch() || cells[i].live)
                    throw std::runtime_error("duplicate prefix");
                cells[i].known = cells[i].live = anchor(price);
            }
            if (!std::cin.eof())
                throw std::runtime_error("text input");
        }
        read(0, text);
        if (!text && (std::getchar() != EOF || std::ferror(stdin)))
            throw std::runtime_error("invalid input length");
    }

    bool check(Index i, unsigned bit, bool refresh) {
        auto edge = move(i, bit, refresh);
        int needed = cells[i].live + weight * edge.match - 1;
        if (cells[edge.to].known >= needed)
            return false;
        if (needed > maximum + 1)
            split(i);
        else
            demand(edge.to, needed);
        return true;
    }

    void emit(Index i) {
        const auto &x = cells[i];
        if (std::putchar(x.branch() ? 255 : maximum + 1 - x.live) == EOF)
            throw std::runtime_error("write failure");
        if (x.branch())
            for (Index j = !i; j < radix; ++j)
                emit(x.child(j));
    }

public:
    Prices(int w, Index cap) : weight(w), maximum(11 * w - 18), limit(cap) {
        // Stable references throughout a refinement.
        cells.reserve(limit);
        prefixes.reserve(limit / radix + 1);
        cells.resize(1);
    }

    void run(bool text) {
        load(text);
        Index old = cells.size();
        for (Index i = 2; i < cells.size(); ++i)
            for (unsigned bit = 0; bit < 2 && !cells[i].branch(); ++bit)
                while (!cells[i].branch() && check(i, bit, false) && i < old) {}
        // Recompute all edges on the final partition. The search heuristic
        // above affects the size of the candidate, never the acceptance rule.
        for (;;) {
            Count edits = 0;
            for (Index i = 2; i < cells.size(); ++i) {
                auto &x = cells[i];
                if (x.known != x.live || !x.known || x.active())
                    throw std::logic_error("incomplete price");
                if (x.branch()) {
                    for (Index j = 0; j < radix; ++j) {
                        if (cells[x.child(j)].live < x.live) {
                            demand(x.child(j), x.live);
                            ++edits;
                        }
                    }
                } else {
                    for (unsigned bit = 0; bit < 2 && !x.branch(); ++bit)
                        edits += check(i, bit, true);
                }
            }
            std::cerr << edits << " repairs\n";
            if (!edits)
                break;
        }
        emit(0);
        if (std::fflush(stdout))
            throw std::runtime_error("flush failure");
        std::cerr << prefixes.size() << " branches, " << probes << " probes, "
                  << conflicts << " refinements\n";
    }
};
} // namespace

int main(int argc, char **argv) try {
    if (argc != 4 || (std::string_view(argv[3]) != "text" && std::string_view(argv[3]) != "binary"))
        throw std::invalid_argument("usage: decimal_density WEIGHT MAX_CELLS text|binary < old > new");
    Prices p(argument(argv[1], 3, 24), argument(argv[2], 20, 4200000000u));
    p.run(std::string_view(argv[3]) == "text");
} catch (const std::exception &e) {
    std::cerr << e.what() << '\n';
    return 1;
}
