// Rebuild the base-five witnesses. See docs/quinary.md.
// The outside uses a complement quotient. Edges retain the orientation
// needed for recovering the literal digits of a complete trajectory.
#include "paired_graph.hpp"
#include <bit>
#include <deque>

namespace {
using namespace paired;
constexpr int radix = 5, sums = 2 * radix - 1, groups = 10;
constexpr unsigned full = (1u << sums) - 1;
const string schedule = "0010010101100100010111";

// Open addressing stores indices. Hash collisions always compare the full
// 64-bit cut, and the outside sentinel is never an ordinary key.
struct Index {
    vector<Id> table;
    std::deque<Count> word;
    Id bound;
    explicit Index(Id maximum) : bound(maximum) {}

    size_t slot(Count x) const {
        Count h = (x ^ (x >> 31)) * 0x9e3779b97f4a7c15ULL;
        size_t i = ((h ^ (h >> 29)) * 0xda942042e4dd58b5ULL) & (table.size() - 1);
        while (table[i] != missing && word[table[i]] != x)
            i = (i + 1) & (table.size() - 1);
        return i;
    }

    Id add(Count x) {
        if (5 * table.size() <= 8 * word.size()) {
            table.assign(std::max<size_t>(32, table.size() * 2), missing);
            for (Id i = 0; i < word.size(); i++)
                table[slot(word[i])] = i;
        }
        Id &id = table[slot(x)];
        if (id == missing) {
            require(word.size() < bound, "state limit, no decision");
            id = word.size();
            word.push_back(x);
        }
        return id;
    }
};

// Given a carry word and parity, return a shortest path to a center
// consisting of either the empty word or a single digit.
void center(const Rules &rules, const string &c, int odd) {
    Center s(rules, schedule, c, odd);
    require(s.width == 64, "center width");
    Index index(35000000);
    std::deque<Id> parent{missing};
    index.add(s.root);
    for (Id i = 0; i < index.word.size(); i++) {
        if (s.visit(index.word[i], true, [&](Word w) {
                if (index.add(Count(w)) == parent.size())
                    parent.push_back(i);
            })) {
            vector<Word> path;
            for (Id j = i; j != missing; j = parent[j])
                path.push_back(index.word[j]);
            std::reverse(path.begin(), path.end());
            std::cout << "C " << c << " " << odd << " " << path.size() - 1 << "\nP";
            for (auto v : path)
                s.print(v, std::cout);
            std::cout << std::endl;
            return;
        }
    }
    std::cout << "C " << c << " " << odd << " -1" << std::endl;
}

// One group runs from immediately after an overflow through the next one.
// Each entry of from[q] lists the output sum and next inward cut, for all
// choices of digits. Images of subsets of sums accelerate the circuit test.
struct Group {
    struct Move {
        unsigned sum;
        Count value;
    };
    std::array<vector<Move>, sums> from;
    unsigned inputs = 0;
    std::array<unsigned short, 1 << sums> forward{}, backward{};
    void finish() {
        for (int q = 0; q < sums; q++) {
            if (!from[q].empty())
                inputs |= 1u << q;
            for (auto m : from[q]) {
                forward[1 << q] |= 1u << m.sum;
                backward[1 << m.sum] |= 1u << q;
            }
        }
        for (unsigned m = 1; m <= full; m++) {
            forward[m] = forward[m & -m] | forward[m & (m - 1)];
            backward[m] = backward[m & -m] | backward[m & (m - 1)];
        }
    }
};

struct Outside : Layout {
    struct Tile {
        int shift;
        unsigned mask;
        Group first;
        vector<Group> entries;
        const Group &at(Count w) const { return entries[(w >> shift) & mask]; }
    };
    std::array<Tile, groups> tiles;
    Count complement = 0;
    Index index{19000000};
    vector<Id> arcs, offsets{0};
    std::map<Id, string> loops;
    explicit Outside(const Rules &r) : Layout(r, schedule) {
        require(width == 64 && growth == groups, "exterior width");
        for (int i = 0; i < p; i++)
            complement |= Count(col(i).count - 1) << offset[i];
        int j = 0, lo = 0;
        for (int i = 0; i < p; i++)
            if (mode[i] == H) {
                Tile &t = tiles[j++];
                t.shift = offset[lo];
                t.mask = (1u << (offset[i + 1] - t.shift)) - 1;
                t.entries.resize(1 + t.mask);
                for (unsigned k = 0; k <= t.mask; k++)
                    build(t.entries[k], lo, i, Count(k) << t.shift, false);
                build(t.first, lo, i, 0, true);
                lo = i + 1;
            }
        require(lo == p, "group alignment");
    }

    void build(Group &g, int lo, int hi, Count w, bool first) {
        for (int q = 0; q < sums; q++) {
            auto visit = [&](auto &&self, int i, int sum, Count v) -> void {
                if (i > hi) {
                    g.from[q].push_back({unsigned(sum), v});
                    return;
                }
                const Column &c = col(i);
                int key = first ? c.code(0, 0) : part(w, i);
                if (key >= c.count)
                    return;
                for (auto m : c.edges[key][sum])
                    if (!first || m.high)
                        self(self, i + 1, m.sum, v | (Count(m.next) << offset[i]));
            };
            visit(visit, lo, q, 0);
        }
        g.finish();
    }

    // To reach a repeatable cut we must be able to continue for two
    // more layers. Require time closure on the first. The second may
    // use any initial and final sum, a cheaper necessary condition.
    bool continues(Count w) const {
        const Group *row[groups];
        for (int i = 0; i < groups; i++) {
            row[i] = &tiles[i].at(w);
            if (!row[i]->inputs)
                return false;
        }
        for (unsigned m = row[0]->inputs; m; m &= m - 1) {
            unsigned initial = m & -m, valid[groups + 1];
            valid[groups] = initial;
            for (int j = groups - 1; j >= 0; j--)
                valid[j] = row[j]->backward[valid[j + 1]];
            auto test = [&](auto &&self, int j, unsigned q, unsigned look) -> bool {
                if (j == groups)
                    return true;
                for (auto e : row[j]->from[q])
                    if (valid[j + 1] >> e.sum & 1u) {
                        unsigned next = tiles[j].at(e.value).forward[look];
                        if (next && self(self, j + 1, e.sum, next))
                            return true;
                    }
                return false;
            };
            if ((valid[0] & initial) && test(test, 0, std::countr_zero(initial), full))
                return true;
        }
        return false;
    }

    string carry(Count w) const {
        string c;
        for (int i = 0; i < p; i++) {
            int k = part(w, i);
            if (k == col(i).neutral(0))
                c += '0';
            else if (k == col(i).neutral(1))
                c += '1';
            else
                return "";
        }
        return c;
    }

    void expand(Count key, bool first) {
        const Group *row[groups];
        unsigned valid[groups + 1];
        for (int j = 0; j < groups; j++)
            row[j] = first ? &tiles[j].first : &tiles[j].at(key);
        for (unsigned starts = row[0]->inputs; starts; starts &= starts - 1) {
            unsigned init = starts & -starts;
            valid[groups] = init;
            for (int j = groups - 1; j >= 0; j--)
                valid[j] = row[j]->backward[valid[j + 1]];
            if (!(valid[0] & init))
                continue;
            auto visit = [&](auto &&self, int j, unsigned q, Count v, unsigned look) -> void {
                if (j == groups) {
                    if (!continues(v))
                        return;
                    Count canon = std::min(v, complement - v);
                    size_t size = index.word.size();
                    Id id = index.add(canon);
                    if (id == size) {
                        auto c = carry(canon);
                        if (!c.empty())
                            loops[id] = c;
                    }
                    arcs.push_back(2 * id + (canon != v));
                    return;
                }
                for (auto e : row[j]->from[q])
                    if (valid[j + 1] >> e.sum & 1u) {
                        auto possible = tiles[j].at(e.value).forward[look];
                        if (possible)
                            self(self, j + 1, e.sum, v | e.value, possible);
                    }
            };
            visit(visit, 0, std::countr_zero(init), 0, full);
        }
    }

    // Keep the subgraph reaching one of the requested terminal cuts.
    void scan(const std::set<string> &goals) {
        index.add(~Count(0));
        for (Id i = 0; i < index.word.size(); i++) {
            expand(index.word[i], i == 0);
            require(arcs.size() < 100000000, "arc limit, no decision");
            offsets.push_back(arcs.size());
        }
        const Id n = index.word.size();
        vector<Id> order, active(n, missing);
        for (auto &[v, c] : loops) {
            std::cout << "N " << c << '\n';
            string flipped = c;
            for (char &x : flipped)
                x ^= 1;
            if (goals.count(c) || goals.count(flipped)) {
                order.push_back(v);
                active[v] = 0;
            }
        }
        require(order.size() == goals.size(), "exterior targets");
        vector<Id> head(n + 1), back(arcs.size());
        for (Id edge : arcs)
            ++head[edge / 2];
        for (Id i = 0; i < n; i++)
            head[i + 1] += head[i];
        for (Id i = 0; i < n; i++)
            for (Id j = offsets[i]; j < offsets[i + 1]; j++)
                back[--head[arcs[j] / 2]] = i;
        for (size_t k = 0; k < order.size(); k++) {
            Id v = order[k];
            for (Id j = head[v]; j < head[v + 1]; j++)
                if (active[back[j]] == missing) {
                    active[back[j]] = 0;
                    order.push_back(back[j]);
                }
        }
        std::cout << "G " << n << ' ' << arcs.size() << ' ' << order.size() << '\n';
        Id next = 0;
        for (Id &x : active)
            if (x != missing)
                x = next++;
        for (Id i = 0; i < n; i++)
            if (active[i] != missing) {
                std::cout << active[i];
                if (i)
                    print(index.word[i], std::cout);
                std::cout << " :";
                for (Id k = offsets[i]; k < offsets[i + 1]; k++) {
                    Id edge = arcs[k], to = active[edge / 2];
                    if (to != missing)
                        std::cout << ' ' << (2 * to + (edge & 1));
                }
                std::cout << '\n';
            }
    }
};
} // namespace

int main(int argc, char **argv) try {
    require(argc == 2, "expected outer or centers");
    Rules r(radix);
    string c;
    if (string(argv[1]) == "centers") {
        int e;
        while (std::cin >> c) {
            require(bool(std::cin >> e) && (e == 0 || e == 1), "parity");
            center(r, c, e);
        }
    } else {
        require(string(argv[1]) == "outer", "unknown task");
        std::set<string> requested;
        while (std::cin >> c)
            requested.insert(c);
        require(!requested.empty(), "no target");
        Outside(r).scan(requested);
    }
    require(std::cin.eof(), "invalid input");
    return 0;
} catch (const std::exception &e) {
    std::cerr << e.what() << '\n';
    return 1;
}
