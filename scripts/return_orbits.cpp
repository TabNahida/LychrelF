// Exact BFS for a repeating group of ordinary additions and one overflow.
// Only interior cuts admit the group action. Start from the actual exterior
// edges and recover a path by lifting every step from its actual source.
#include "return_cuts.hpp"
#include <charconv>
#include <string_view>
#include <unordered_map>

namespace {
using namespace lychrel::returns;
using K = std::uint64_t;

class Symmetry {
    int parts, width, block, field, first, shift;
    K ordinary, offset, mask, even = 0, extent = 0;

    K invert(K x) const {
        // Complement every digit and both carries. U goes to b-1-U,
        // so the stored U+1 is subtracted from b+1 in each field.
        return (extent - (x & offset)) | (~x & ordinary) |
               ((x & even) << 1) | ((x >> 1) & even);
    }
    K rotate(K x) const {
        auto cycle = [&](K area, int size) {
            K y = x & area;
            return ((y >> size) | (y << (size * (parts - 1)))) & area;
        };
        return cycle(mask, 2) | cycle(ordinary, block) | cycle(offset, field);
    }

public:
    explicit Symmetry(const Layout &l) :
        parts(l.g), width(l.p), block(2*l.ordinary/parts), field(l.field),
        first(2*parts), shift(2*width) {
        if (width % parts || shift+parts*field > 64)
            throw std::invalid_argument("unequal groups or excessive key width");
        mask = (K(1) << first) - 1;
        ordinary = ((K(1) << shift) - 1) ^ mask;
        offset = ((K(1) << (parts*field)) - 1) << shift;
        for (int j = 0; j < parts; ++j) {
            if (l.end[j] != (j+1)*width/parts - 1)
                throw std::invalid_argument("nonuniform overflow spacing");
            even |= K(1) << (2*j);
            extent |= K(l.b+1) << (shift+j*field);
        }
    }
    template<class F> void each(K x, F f) const {
        for (int j = 0; j < parts; ++j) {
            f(x);
            f(invert(x));
            x = rotate(x);
        }
    }
    K canonical(K x) const {
        K best = x;
        each(x, [&](K y) { best = std::min(best, y); });
        return best;
    }
};

// Store full representatives. A collision never discards a distinct cut.
struct Queue {
    std::vector<K> keys;
    std::vector<Id> parent, table;
    Id limit;
    explicit Queue(Id maximum) : limit(maximum) {
        keys.reserve(limit);
        parent.reserve(limit);
        table.resize(std::bit_ceil((K(limit)*5+3)/4), none);
    }
    void add(K x, Id from) {
        K h = x * 0x9e3779b97f4a7c15ULL;
        h = (h ^ (h >> 29)) * 0xd1b54a32d192ed03ULL;
        std::size_t i = (h ^ (h >> 31)) & (table.size() - 1);
        while (table[i] != none) {
            if (keys[table[i]] == x)
                return;
            i = (i+1) & (table.size() - 1);
        }
        if (keys.size() >= limit)
            throw std::length_error("representative limit reached without a decision");
        table[i] = keys.size();
        keys.push_back(x);
        parent.push_back(from);
    }
};

I integer(std::string_view s, I lo, I hi) {
    I n;
    auto [end, ec] = std::from_chars(s.begin(), s.end(), n);
    if (ec != std::errc{} || end != s.end() || n < lo || n > hi)
        throw std::invalid_argument("integer out of range");
    return n;
}

bool flag(std::string_view s, std::string_view yes, std::string_view no) {
    if (s != yes && s != no)
        throw std::invalid_argument("unknown search option");
    return s == yes;
}

void solve(I base, const std::string &pattern, Id limit, bool forward, bool audit) {
    Inward in(pattern);
    Outward out(pattern);
    in.radix(base);
    out.radix(base);
    Symmetry group(in);
    std::vector<I> digits;
    middles(digits, base-1, in.p, in.g, audit);
    std::vector<K> exterior, terminal;
    for (const auto &e : in.edges(0, true, audit))
        exterior.push_back(e.to);
    for (I d : digits)
        terminal.push_back(in.stable(d));
    // This is essential for the lift. An individual prescribed middle
    // digit need not admit either symmetry.
    for (K x : terminal)
        group.each(x, [&](K y) {
            if (std::find(terminal.begin(), terminal.end(), y) == terminal.end())
                throw std::logic_error("terminal set is not invariant");
        });
    K mask = in.choices;
    std::unordered_map<K, std::vector<K>> goals;
    for (K x : forward ? terminal : exterior)
        group.each(x, [&](K y) { goals[y & ~mask].push_back(y); });
    Queue q(limit);
    for (K x : forward ? exterior : terminal)
        q.add(group.canonical(x), none);
    for (Id i = 0; i < q.keys.size(); ++i) {
        K x = q.keys[i];
        auto it = goals.find(x & ~mask);
        if (it != goals.end() && std::any_of(it->second.begin(), it->second.end(),
            [&](K y) { return forward ? x == y : meet(y, x, mask); })) {
            std::vector<K> path;
            for (Id j = i; j != none; j = q.parent[j])
                path.push_back(q.keys[j]);
            if (forward)
                std::reverse(path.begin(), path.end());
            std::vector<I> high, low;
            Key prev = 0;
            for (K representative : path) {
                bool found = false;
                for (const auto &e : in.edges(prev, high.empty(), audit)) {
                    group.each(representative, [&](K t) { found |= meet(e.to, t, mask); });
                    if (found) {
                        high.push_back(e.high);
                        low.push_back(e.low);
                        prev = e.to;
                        break;
                    }
                }
                if (!found)
                    throw std::logic_error("path lift failed");
            }
            for (I d : digits) {
                if (in.stable(d) != prev)
                    continue;
                std::cout << "H " << base << ' ' << d << ' ' << high.size();
                for (I z : high)
                    std::cout << ' ' << z;
                for (auto j = low.rbegin(); j != low.rend(); ++j)
                    std::cout << ' ' << *j;
                std::cout << "\nR " << i+1 << '\n';
                return;
            }
            throw std::logic_error("terminal lift failed");
        }
        if (forward) {
            for (auto e : in.edges(x, false, audit))
                q.add(group.canonical(e.to), i);
        } else {
            for (auto y : out.edges(x, audit))
                q.add(group.canonical(y), i);
        }
    }
    std::cout << "E " << q.keys.size() << '\n';
}
} // namespace

int main(int argc, char **argv) try {
    if (argc != 6)
        throw std::invalid_argument("usage: return_orbits BASE SCHEDULE CAP in|out interval|packed");
    solve(integer(argv[1], 3, 1000000000), argv[2], integer(argv[3], 1, 1000000000),
          flag(argv[4], "in", "out"), flag(argv[5], "packed", "interval"));
} catch (const std::exception &e) {
    std::cerr << e.what() << '\n';
    return 1;
}
