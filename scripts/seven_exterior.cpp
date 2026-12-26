// Reachable short closed walks of exterior cuts in base seven.
// One segment is zero to three ordinary additions and the next overflow.
// All adjacency lists retain multiplicity. See docs/seven-returns.md.
#include "paired_graph.hpp"
#include <numeric>
#include <unordered_set>
#include <omp.h>

namespace {
using namespace std;
using paired::require;
using Key = __uint128_t;
using U = uint64_t;
constexpr int base = 7, sums = 13, groups = 21;

struct Jump {
    int sum, out;
    auto operator<=>(const Jump &) const = default;
};

struct Table {
    array<vector<Jump>, sums> edges;
    unsigned input = 0, pred[sums]{}, images[2][128]{};
    void finish() {
        unsigned post[sums]{};
        for (int q = 0; q < sums; ++q) {
            if (!edges[q].empty())
                input |= 1u << q;
            for (auto e : edges[q]) {
                post[q] |= 1u << e.sum;
                pred[e.sum] |= 1u << q;
            }
        }
        for (int i = 0; i < 2; i++)
            for (unsigned j = 1; j < 128; j++) {
                unsigned q = 7 * i + countr_zero(j);
                images[i][j] = images[i][j & (j - 1)] | (q < sums ? post[q] : 0);
            }
    }
    unsigned image(unsigned x) const { return images[0][x & 127] | images[1][x >> 7]; }
};

struct Tables {
    paired::Rules rules{base};
    vector<Table> stored[5];
    Table first[5];

    // Compute each single-column table a second time using carry bits.
    // The production solver uses the direct digit equations in paired_graph.hpp.
    void audit() const {
        for (auto kind : {paired::O, paired::H}) {
            const auto &col = rules.columns[kind];
            for (int k = 0; k < col.count; k++) {
                auto [a, d] = col.cut(k);
                for (int q = 0; q < sums; q++) {
                    vector<array<int, 4>> digits, carries;
                    for (auto m : col.edges[k][q])
                        digits.push_back({m.sum, m.next, m.high, m.low});
                    int x = (q + d) % base, D = (q + d) / base;
                    for (int h = 0; h <= 1; h++) {
                        int y = kind == paired::O ? q + base * a + h : a + h;
                        int A = kind == paired::O ? -h : q - base * h;
                        if (y >= 0 && y < base && A >= -1 && A < col.up)
                            carries.push_back({x + y, col.code(A, D), y, x});
                    }
                    sort(digits.begin(), digits.end());
                    sort(carries.begin(), carries.end());
                    require(digits == carries, "inconsistent local rules");
                }
            }
        }
    }

    void fill(Table &t, int length, unsigned key, bool edge) const {
        for (int source = 0; source < sums; source++) {
            auto step = [&](auto &&self, int i, int q, int out) -> void {
                if (i == length) {
                    t.edges[source].push_back({q, out});
                    return;
                }
                const auto &col = rules.columns[i + 1 == length ? paired::H : paired::O];
                int x = edge ? col.code(0, 0) : (key >> (2 * i)) & (col.count - 1);
                for (auto m : col.edges[x][q])
                    if (!edge || m.high > 0)
                        self(self, i + 1, m.sum, out | (m.next << (2 * i)));
            };
            step(step, 0, source, 0);
        }
        t.finish();
    }
    Tables() {
        audit();
        for (int l = 1; l <= 4; l++) {
            fill(first[l], l, 0, true);
            stored[l].resize(1 << (2 * l + 2));
            for (unsigned k = 0; k < stored[l].size(); k++)
                fill(stored[l][k], l, k, false);
        }
    }
};

struct Pattern {
    const Tables &tables;
    int g, width = 0, rotate = 0;
    int span[groups]{}, shift[groups]{}, mask[groups]{};
    const Table *tab[groups]{};
    unsigned viable[groups + 1]{};
    Key full;

    Pattern(const Tables &t, int count, const int *seq, int period) : tables(t), g(count) {
        for (int i = 0; i < g; i++) {
            int l = span[i] = seq[i + 1];
            shift[i] = width;
            mask[i] = (1 << (2 * l + 2)) - 1;
            width += 2 * l + 2;
        }
        require(width < 128 && period >= 1 && g % period == 0, "width or period");
        if (period < g)
            rotate = shift[period];
        full = (Key(1) << width) - 1;
    }
    string schedule() const {
        string s;
        for (int i = 0; i < g; i++)
            s += string(span[i] - 1, '0') + "1";
        return s;
    }

    // In base seven both column alphabets have power-of-two size.
    // Complementing every digit reverses every field of the cut.
    Key canonical(Key x) const {
        Key best = min(x, full ^ x);
        if (rotate)
            for (int r = rotate; r < width; r += rotate) {
                Key y = (x >> r) | ((x & ((Key(1) << r) - 1)) << (width - r));
                best = min(best, min(y, full ^ y));
            }
        return best;
    }
    void emit(int j, int s, Key v, unsigned next, vector<Key> &out) const {
        if (j == g) {
            out.push_back(v);
            return;
        }
        for (auto m : tab[j]->edges[s])
            if (viable[j + 1] >> m.sum & 1) {
                // A cut on an infinite path needs at least one further row.
                // Test only its emitted prefix, leaving both ends free.
                unsigned live = next ? tables.stored[span[j]][m.out].image(next) : 0;
                if (!next || live)
                    emit(j + 1, m.sum, v | (Key(m.out) << shift[j]), live, out);
            }
    }
    void expand(Key x, bool edge, vector<Key> &out, bool raw = false) {
        out.clear();
        for (int i = 0; i < g; i++) {
            int l = span[i];
            tab[i] = edge ? &tables.first[l] : &tables.stored[l][(x >> shift[i]) & mask[i]];
            if (!tab[i]->input)
                return;
        }
        for (unsigned m = tab[0]->input; m; m &= m - 1) {
            int source = countr_zero(m);
            unsigned r = viable[g] = 1u << source;
            for (int i = g - 1; i >= 0 && r; --i) {
                unsigned q = 0;
                for (unsigned k = r; k; k &= k - 1)
                    q |= tab[i]->pred[countr_zero(k)];
                r = viable[i] = q;
            }
            if (r >> source & 1)
                emit(0, source, 0, (edge || raw) ? 0 : (1u << sums) - 1, out);
        }
    }
    string neutral(Key x) const {
        string c;
        for (char h : schedule()) {
            int length = h == '1' ? 4 : 2;
            int top = (1 << length) - 1, z = x & top;
            require(z == 0 || z == top, "non-neutral stationary cut");
            c += z ? '1' : '0';
            x >>= length;
        }
        return c;
    }
};

struct Hash {
    size_t operator()(Key x) const {
        U a = U(x) * 0x9e3779b97f4a7c15ULL + U(x >> 64) * 0x94d049bb133111ebULL;
        a = (a ^ (a >> 32)) * 0xbf58476d1ce4e5b9ULL;
        return a ^ (a >> 32);
    }
};
struct Frame {
    Key key;
    vector<Key> next;
    size_t height = 0;
};
struct Entry {
    Key key{};
    unsigned epoch = 0;
    size_t height = 0;
};
struct Counts {
    U schedules = 0, skipped = 0, work = 0, heads = 0, probes = 0, pending = 0;
    size_t longest = 0;
};
struct Search {
    const Tables &tables;
    int p, g;
    U limit;
    Counts total;
    vector<Entry> closed;
    unsigned epoch = 0;
    vector<Frame> path;
    vector<Key> scratch;
    unordered_set<Key, Hash> active;
    set<Key> heads;
    vector<bool> eligible;
    int maximum;
    int seq[groups + 1]{};
    using Pred = array<unsigned char, 8>;
    Pred before[5]{};
    unsigned finish[groups + 1][43][8]{};

    Search(const Tables &t, int steps, int growth, U cap)
        : tables(t), p(steps), g(growth), limit(cap), closed(1 << 18) {
        require(p >= 3 && p <= 42 && g >= 1 && g <= groups && 2 * g <= p && p <= 3 * g && cap > 0,
                "range");
        // The two outer blocks have widths a and z with a+z <= g.
        // Their common period divides lcm(a,z). A single block gives g.
        maximum = g;
        for (int a = 1; a < g; a++)
            for (int z = 1; a + z <= g; z++)
                maximum = max(maximum, lcm(a, z));
        eligible.resize(maximum + 1);
        auto include = [&](int n) {
            for (int i = 1; i <= n; i++)
                if (n % i == 0)
                    eligible[i] = true;
        };
        include(g);
        for (int a = 1; a < g; a++)
            for (int z = 1; a + z <= g; z++)
                include(lcm(a, z));
        for (int l = 1; l <= 4; l++)
            for (int x = 1; x <= 7; x++)
                for (auto e : tables.first[l].edges[x]) {
                    require(e.sum >= 1 && e.sum <= 7, "endpoint sum");
                    auto &y = before[l][e.sum];
                    require(!y || y == x, "nonunique endpoint predecessor");
                    y = x;
                }
        for (int x = 1; x <= 7; x++)
            finish[0][0][x] = 1u << x;
        for (int n = 1; n <= g; n++)
            for (int q = n; q <= p; q++)
                for (int l = 1; l <= min(q, 4); l++)
                    for (int y = 1; y <= 7; y++) {
                        int x = before[l][y];
                        if (x)
                            finish[n][q][x] |= finish[n - 1][q - l][y];
                    }
    }
    Entry &cached(Key x) { return closed[Hash{}(x) & (closed.size() - 1)]; }
    // A projected back edge selects the start. The short-walk test itself
    // never quotients a cut, so even walks that change orientation are tested.
    void check_walks(Pattern &a, Key head) {
        int loops = 0;
        U probes = 0;
        auto walk = [&](auto &&self, Key x, int len, bool moved) -> void {
            require(++probes <= limit, "short-walk budget, no conclusion");
            vector<Key> row;
            a.expand(x, false, row);
            for (auto y : row) {
                if (y == head) {
                    if (len == 1)
                        ++loops;
                    require(!moved || !eligible[len], "nonstationary closed walk");
                }
                if (len < maximum)
                    self(self, y, len + 1, moved || y != head);
            }
        };
        walk(walk, head, 1, false);
        total.probes += probes;
        require(loops <= 1, "ambiguous loop");
        if (loops)
            cout << "N " << a.schedule() << " " << a.neutral(head) << '\n';
    }

    // Cache only fully processed subtrees. A collision costs another
    // traversal, never an equality test. The active path is stored exactly.
    void visit(int period) {
        ++total.schedules;
        if (g * 2 == p && seq[1] == 2 && period == 1) {
            ++total.skipped;
            return;
        }
        Pattern a(tables, g, seq, period);
        if (++epoch == 0)
            throw runtime_error("cache epoch");
        active.clear();
        heads.clear();
        size_t d = 0;
        if (path.empty())
            path.emplace_back();
        path[0].height = 0;
        a.expand(0, true, path[0].next);
        U work = 0;
        for (;;) {
            auto &f = path[d];
            if (f.next.empty()) {
                if (!d)
                    break;
                active.erase(f.key);
                cached(f.key) = {f.key, epoch, f.height};
                path[d - 1].height = max(path[d - 1].height, f.height + 1);
                --d;
                continue;
            }
            if (++work > limit) {
                ++total.pending;
                cout << "? " << a.schedule() << endl;
                return;
            }
            Key x = a.canonical(f.next.back());
            f.next.pop_back();
            auto &old = cached(x);
            if (old.epoch == epoch && old.key == x) {
                f.height = max(f.height, old.height + 1);
                continue;
            }
            f.height = max(f.height, size_t(1));
            a.expand(x, false, scratch);
            if (scratch.empty())
                continue;
            if (!active.insert(x).second) {
                heads.insert(x);
                continue;
            }
            ++d;
            require(d < 1000000, "depth budget, no conclusion");
            if (d == path.size())
                path.emplace_back();
            path[d].height = 0;
            path[d].key = x;
            path[d].next.swap(scratch);
        }
        for (auto x : heads)
            check_walks(a, x);
        total.heads += heads.size();
        total.work += work;
        size_t high = heads.empty() ? path[0].height : 0;
        total.longest = max(total.longest, high);
        if (work > 5000000)
            cout << "B " << a.schedule() << " " << work << " " << high << endl;
    }

    // Descending necklace recursion. Every start and end is just after
    // an overflow, where the pair sum lies in 1..7.
    void list(int i, int d, int rem, const Pred &origin) {
        if (i > g) {
            if (!rem && g % d == 0)
                visit(d);
            return;
        }
        int upper = seq[i - d];
        for (int l = min(upper, rem - g + i); l >= max(1, rem - 4 * (g - i)); --l) {
            Pred next{};
            bool alive = false;
            for (int y = 1; y <= 7; y++) {
                next[y] = origin[before[l][y]];
                alive |= finish[g - i][rem - l][y] >> next[y] & 1;
            }
            if (!alive)
                continue;
            seq[i] = l;
            list(i + 1, l == upper ? d : i, rem - l, next);
        }
    }

    int decode(const string &s) {
        int n = 0, span = 0;
        require(int(s.size()) == p && s.back() == '1' && s.find_first_not_of("01") == string::npos,
                "schedule");
        for (char x : s) {
            if (++span > 4)
                throw invalid_argument("segment length");
            if (x == '1')
                seq[++n] = exchange(span, 0);
        }
        require(n == g, "growth");
        for (int i = 1; i <= g; i++)
            if (g % i == 0 && equal(seq + 1, seq + g + 1 - i, seq + 1 + i))
                return i;
        throw logic_error("no period");
    }
    void retry(const string &s) {
        visit(decode(s));
        report();
    }

    // No quotient, no deduplication. An empty level is decisive even
    // if the exact same cut was processed at many earlier depths.
    void layers(const string &s) {
        Pattern a(tables, g, seq, decode(s));
        int threads = omp_get_max_threads();
        vector<vector<Key>> v(threads), out(threads);
        a.expand(0, true, v[0]);
        size_t widest = 0;
        U work = 0, d = 0;
        for (;;) {
            size_t n = 0;
            for (auto &row : v)
                n += row.size();
            if (!n)
                break;
            require(n <= 20000000 && n <= limit - work, "layer budget, no conclusion");
            ++d;
            work += n;
            widest = max(widest, n);
            for (auto &row : out)
                row.clear();
#pragma omp parallel firstprivate(a)
            {
                vector<Key> scratch;
                auto &b = out[omp_get_thread_num()];
                for (const auto &row : v) {
#pragma omp for schedule(dynamic, 512) nowait
                    for (Key x : row) {
                        a.expand(x, false, scratch);
                        b.insert(b.end(), scratch.begin(), scratch.end());
                    }
                }
            }
            v.swap(out);
        }
        // The prefix filter can remove the very last pair of a finite
        // agreement. Recover every unfiltered extension of the final row.
        vector<Key> tail;
        size_t last = 0;
        for (auto &row : out)
            for (auto x : row) {
                ++last;
                a.expand(x, false, scratch, true);
                tail.insert(tail.end(), scratch.begin(), scratch.end());
            }
        sort(tail.begin(), tail.end());
        cout << "U " << s << " " << d << " " << work << " " << widest << " " << last << " "
             << tail.size() << '\n';
        if (p == 41) {
            if (tail.empty()) {
                for (auto &row : out)
                    tail.insert(tail.end(), row.begin(), row.end());
                sort(tail.begin(), tail.end());
            }
            for (auto x : tail)
                cout << "F " << U(x >> 64) << " " << U(x) << '\n';
        }
        cout.flush();
    }

    void run() {
        seq[0] = 4;
        list(1, 1, p, {0, 1, 2, 3, 4, 5, 6, 7});
        report();
    }
    void report() const {
        cout << "R " << p << " " << g << " " << total.schedules << " " << total.skipped << " "
             << total.work << " " << total.longest << " " << total.heads << " " << total.probes
             << " " << total.pending << endl;
    }
};
} // namespace
int main(int argc, char **argv) try {
    Tables tables;
    U cap;
    if (argc == 1) {
        int p, g;
        while (cin >> p >> g >> cap)
            Search(tables, p, g, cap).run();
    } else {
        require(argc == 2, "expected --layers or --retry");
        string mode = argv[1], s;
        while (cin >> s >> cap) {
            Search test(tables, s.size(), count(s.begin(), s.end(), '1'), cap);
            if (mode == "--layers")
                test.layers(s);
            else if (mode == "--retry")
                test.retry(s);
            else
                throw invalid_argument("mode");
        }
    }
    if (!cin.eof())
        throw invalid_argument("bad input");
} catch (const exception &e) {
    cerr << e.what() << '\n';
    return 1;
}
