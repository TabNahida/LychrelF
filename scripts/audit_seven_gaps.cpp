// Forward verification for the base-seven seam and centre exclusions.
// Work with the two literal output digits, without using paired_join.hpp.
#include "paired_graph.hpp"
#include <omp.h>
namespace {
using namespace paired;
using namespace std;

// For a seam, split at EVERY overflow (including H). At most three
// ordinary additions follow, so even the largest part takes just 10 bits.
struct Part {
    struct Move {
        unsigned sum, inner;
    };
    vector<Move> choices[13];
    unsigned inputs = 0, before[13]{}, after[13]{};
    unsigned image(unsigned mask) const {
        unsigned out = 0;
        for (; mask; mask &= mask - 1)
            out |= after[countr_zero(mask)];
        return out;
    }
};
struct Audit {
    struct Block {
        int offset, mask;
        vector<Part> parts;
    };
    vector<Block> blocks;
    Word root = 0;
    Audit(const Rules &rules, const string &bits, string c, unsigned mask) {
        int g = 0;
        vector<Mode> modes;
        for (char b : bits)
            modes.push_back(b == '0' ? O : (mask >> g++ & 1 ? L : H));
        require(mask && mask < (1u << g) && 2 * popcount(mask) < g, "audit mask");
        int begin = find(modes.begin(), modes.end(), L) - modes.begin();
        rotate(modes.begin(), modes.begin() + begin, modes.end());
        rotate(c.begin(), c.begin() + begin, c.end());
        int width = 0;
        for (int i = 0; i < int(modes.size());) {
            int j = i + 1;
            while (j < int(modes.size()) && modes[j] == O)
                ++j;
            int w = 2 * (j - i) + 2;
            require(w <= 10 && width + w < 128, "part size");
            auto &block = blocks.emplace_back();
            block.offset = width;
            block.mask = (1 << w) - 1;
            block.parts.resize(1 << w);
            for (int r = i; r < j; r++) {
                auto &col = rules.columns[modes[r]];
                root |= Word(col.neutral(c[r] - '0')) << width;
                width += col.width;
            }
            for (int z = 0; z <= block.mask; z++) {
                auto &p = block.parts[z];
                for (int start = 0; start < 13; start++) {
                    auto trace = [&](auto &&self, int r, int shift, unsigned q,
                                     unsigned out) -> void {
                        if (r == j) {
                            p.choices[start].push_back({q, out});
                            p.inputs |= 1u << start;
                            p.before[q] |= 1u << start;
                            p.after[start] |= 1u << q;
                            return;
                        }
                        auto &col = rules.columns[modes[r]];
                        auto key = (z >> shift) & (col.count - 1);
                        for (auto m : col.edges[key][q])
                            self(self, r + 1, shift + col.width, m.sum, out | (m.next << shift));
                    };
                    trace(trace, i, 0, start, 0);
                }
                if (modes[i] == L)
                    require(popcount(p.inputs) <= 1, "multiple L sums");
            }
            i = j;
        }
    }

    template <class F> void next(Word x, F emit) const {
        const Part *row[21];
        unsigned live[22];
        int n = blocks.size();
        for (int i = 0; i < n; i++) {
            auto &b = blocks[i];
            row[i] = &b.parts[(x >> b.offset) & b.mask];
        }
        live[n] = row[0]->inputs;
        for (int i = n - 1; i >= 0; i--) {
            unsigned a = 0;
            for (unsigned t = live[i + 1]; t; t &= t - 1)
                a |= row[i]->before[countr_zero(t)];
            if (!a)
                return;
            live[i] = a;
        }
        // Carry possible sums on the following layer too. The first
        // part starts at L, whose input set is empty or a singleton.
        auto walk = [&](auto &&self, int i, int q, Word out, unsigned reachable,
                        unsigned start) -> void {
            auto &b = blocks[i];
            for (auto m : row[i]->choices[q])
                if ((live[i + 1] >> m.sum) & 1) {
                    auto &k = b.parts[m.inner];
                    unsigned t = k.image(i ? reachable : k.inputs);
                    if (!t)
                        continue;
                    Word u = out | (Word(m.inner) << b.offset);
                    if (i + 1 < n)
                        self(self, i + 1, m.sum, u, t, i ? start : k.inputs);
                    else if (t & (i ? start : k.inputs))
                        emit(u);
                }
        };
        walk(walk, 0, countr_zero(live[0]), 0, 0, 0);
    }
};

// For the large all-001 centres, build the unrestricted literal table
// from the first L to the next L. No fixed point deletion, quotient of
// first departures, or carry-based inverse generation is used.
struct Uniform {
    struct Option {
        unsigned need, permit;
        Word inner;
    };
    struct Cell {
        unsigned offset, length;
        bool final;
    };
    vector<array<Cell, 13>> table;
    vector<Option> options;
    vector<int> demand;
    int n;
    Word root;
    Uniform(const Rules &rules, const string &s, const string &c, int e)
        : table(65536), demand(65536) {
        Center source(rules, s, c, e);
        root = source.root;
        n = source.groups;
        require(n >= 2 && n <= 7 && source.width == 16 * n, "uniform group width");
        for (int i = 0; i < n; i++) {
            int j = 6 * i;
            require(source.mode[j] == L && source.mode[j + 3] == H && source.mode[j + 1] == O &&
                        source.mode[j + 2] == O && source.mode[j + 4] == O &&
                        source.mode[j + 5] == O,
                    "irregular centre");
        }
        for (int k = 0; k < 65536; k++) {
            const auto &a = source.get(0, k);
            demand[k] = a.demand;
            for (int t = 0; t < 13; t++) {
                auto &cell = table[k][t];
                cell = {unsigned(options.size()), 0, a.cap == t};
                for (Id child : a.steps[t]) {
                    const auto &v = source.get(0, child);
                    if (v.viable) {
                        options.push_back({1u << v.demand, unsigned(v.viable), child});
                        cell.length++;
                    }
                }
            }
        }
    }
    template <class F> void next(Word x, F emit) const {
        Cell row[7];
        int first = 0;
        bool accept = true;
        for (int i = 0; i < n; i++) {
            int j = i + 1 == n ? 0 : i + 1;
            row[i] = table[uint16_t(x >> (16 * i))][demand[uint16_t(x >> (16 * j))]];
            accept &= row[i].final;
            if (!accept && !row[i].length)
                return;
            if (row[i].length < row[first].length)
                first = i;
        }
        if (accept)
            throw runtime_error("uniform terminal");
        if (!row[first].length)
            return;
        // Visit the groups in reverse order, matching the next demand.
        auto join = [&](auto &&self, int i, int left, Word out, unsigned next,
                        unsigned first_mask) -> void {
            auto cell = row[i];
            for (unsigned k = cell.offset; k < cell.offset + cell.length; k++) {
                const auto &v = options[k];
                if (!(v.permit & next))
                    continue;
                auto y = out | (v.inner << (16 * i));
                if (left > 1)
                    self(self, i ? i - 1 : n - 1, left - 1, y, v.need,
                         left == n ? v.permit : first_mask);
                else if (first_mask & v.need)
                    emit(y);
            }
        };
        join(join, first, n, 0, ~0u, 0);
    }
};

template <class Test> void run(const Test &t) {
    vector<Word> jobs;
    int loops = 0;
    t.next(t.root, [&](Word x) {
        if (x == t.root)
            loops++;
        else
            jobs.push_back(x);
    });
    require(loops == 1, "missing or multiple neutral loops");
    Count total = 1;
    int longest = 0;
    bool failure = false;
#pragma omp parallel for schedule(dynamic, 1) reduction(+ : total) reduction(max : longest)        \
    reduction(|| : failure)
    for (auto x : jobs) {
        try {
            vector<pair<Word, int>> stack{{x, 1}};
            while (!stack.empty()) {
                auto [u, d] = stack.back();
                stack.pop_back();
                longest = max(longest, d);
                require(++total <= 10000000000ULL && d < 2500, "unresolved audit");
                t.next(u, [&](Word y) { stack.emplace_back(y, d + 1); });
            }
        } catch (const exception &) {
            failure = true;
        }
    }
    require(!failure, "terminal or unfinished audit");
    cout << total << " " << longest << endl;
}
} // namespace
int main() try {
    Rules rules(7);
    string s, c;
    char kind;
    int k;
    while (cin >> kind >> s >> c >> k) {
        require(s.size() <= 42 && count(s.begin(), s.end(), '1') <= 21 && s.size() == c.size() &&
                    s.find_first_not_of("01") == string::npos &&
                    c.find_first_not_of("01") == string::npos,
                "schedule");
        cout << kind << " " << s << " " << c << " " << k << " ";
        if (kind == 'S')
            run(Audit(rules, s, c, k));
        else if (kind == 'U')
            run(Uniform(rules, s, c, k));
        else if (kind == 'C') {
            Center a(rules, s, c, k);
            Graph h(a.root, 1000000);
            a.run(h, false);
            require(a.caps.empty(), "centre accepted");
            cout << h.states.size() << " " << h.links.size() << endl;
        } else
            throw runtime_error("kind");
    }
    require(cin.eof(), "input");
} catch (const exception &e) {
    cerr << e.what() << '\n';
    return 1;
}
