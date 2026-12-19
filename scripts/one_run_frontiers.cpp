// Exhaustive constant-run cut searches for bases six and ten.
// Compile with g++ -std=c++20 -O3 -fopenmp. See docs/one-run-frontiers.md.
#include <algorithm>
#include <array>
#include <bit>
#include <cstdint>
#include <iostream>
#include <stdexcept>
#include <string>
#include <unordered_set>
#include <vector>
#ifdef _OPENMP
#include <omp.h>
#else
int omp_get_max_threads() { return 1; }
#endif

// Standard jobs use GCC's double-width integer. For cuts of more
// than 128 bits the runner builds a second executable with Clang.
#ifdef WIDE_CUT
using Word = unsigned _BitInt(256);
#else
using Word = __uint128_t;
#endif
using Count = std::uint64_t;
struct Hash {
    size_t operator()(Word w) const {
        Count v = Count(w)*0x9e3779b97f4a7c15ULL ^ Count(w>>64)*0x94d049bb133111ebULL;
#ifdef WIDE_CUT
        v ^= Count(w>>128)*0xbf58476d1ce4e5b9ULL;
#endif
        return v;
    }
};

constexpr int max_runs = 31;
constexpr int max_sum_count = 19;
constexpr int max_span = 5;

struct Move {
    int sum, code;
};
struct Table {
    std::array<std::vector<Move>, max_sum_count> from;
    // A subset of at most 19 sums splits into three seven-bit masks.
    // Their table images combine by union.
    unsigned image[3][128] = {};
    void finish() {
        for (int a=0; a<3; ++a) {
            for (int k=1; k<128; ++k) {
                int q=a*7+std::countr_zero(unsigned(k));
                image[a][k] = image[a][k & (k-1)];
                if (q<max_sum_count) for (auto e:from[q]) image[a][k] |= 1u<<e.sum;
            }
        }
    }
    unsigned reach(unsigned s) const {
        return image[0][s&127]|image[1][(s>>7)&127]|image[2][s>>14];
    }
    unsigned inputs = 0;
    unsigned predecessors[max_sum_count] = {};
};

struct Rules {
    int b, extra;
    std::array<std::vector<Table>, max_span+1> tables;
    std::array<Table, max_span+1> outer;
    int bits(int span) const { return 2*span + extra; }

    // Read span-1 ordinary phases and one overflowing phase. At the
    // last phase, defer H by storing the offset z=q-b*h, encoded as z+1.
    void build(Table &t, int code, int left, int start, int q, int result,
               int shift, bool first) const {
        int low = q + (code & 1);
        int x = low % b, C = low / b;
        if (left == 1) {
            for (int h = first; h <= 1; ++h) {
                int y = first ? 1 : (code>>1)-1+h;
                int z = q-b*h;
                if (z < -1 || z >= b || y < 0 || y >= b) continue;
                int out = result | ((C+2*(z+1))<<shift);
                t.from[start].push_back({x+y, out});
                t.inputs |= 1u<<start;
                t.predecessors[x+y] |= 1u<<start;
            }
        } else {
            int h = (code>>1)&1;
            for (int H = 0; H <= 1; ++H) {
                int y = q+H-b*h;
                if (y < int(first) || y >= b) continue;
                build(t, code>>2, left-1, start, x+y,
                      result | ((C+2*H)<<shift), shift+2, first);
            }
        }
    }

    explicit Rules(int base) : b(base), extra(b == 6 ? 2 : 3) {
        if (b != 6 && b != 10) throw std::invalid_argument("base");
        for (int l = 1; l <= max_span; ++l) {
            tables[l].resize(1<<bits(l));
            for (int q = 0; q <= 2*b-2; ++q) {
                build(outer[l], 0, l, q, q, 0, 0, true);
                for (int u = 0; u < (1<<bits(l)); ++u)
                    build(tables[l][u], u, l, q, q, 0, 0, false);
            }
            for (auto &t : tables[l]) t.finish();
        }
    }
};

struct Pattern {
    const Rules &rules;
    int g = 0, width = 0, rotation = 0;
    int span[max_runs], shift[max_runs], mask[max_runs];
    std::vector<Word> targets;

    Word canonical(Word s) const {
        if (!rotation) return s;
        Word best = s;
        for (int j = rotation; j < width; j += rotation) {
            Word u = (s>>j) | ((s&((Word(1)<<j)-1))<<(width-j));
            if (u < best) best = u;
        }
        return best;
    }

    Pattern(const Rules &r, const std::string &bits) : rules(r) {
        int l = 0;
        for (char bit : bits) {
            ++l;
            if (bit != '1') continue;
            if (g >= max_runs || l > max_span) throw std::invalid_argument("span");
            span[g] = l;
            shift[g] = width;
            mask[g] = (1<<r.bits(l))-1;
            width += r.bits(l);
            ++g;
            l = 0;
        }
        if (l || !g || width > int(8*sizeof(Word))) throw std::invalid_argument("encoding");
        for (int k = 1; k < g; ++k) {
            bool same = true;
            for (int j = 0; j < g; ++j)
                if (span[j] != span[(j+k)%g]) same = false;
            if (same) { rotation = shift[k]; break; }
        }
        // Check every recurrent bulk, even those excluded by digit sum.
        for (int start = 1; start < r.b-1; ++start) {
            int d = start;
            Word t = 0;
            for (int i = 0; i < g; ++i) {
                for (int j = 0; j < span[i]; ++j) {
                    int c = 2*d/r.b, rem = 2*d%r.b;
                    int v = j+1 == span[i] ? rem+1 : c;
                    t |= Word(c+2*v)<<(shift[i]+2*j);
                    d = rem+c;
                }
            }
            if (d == start) targets.push_back(canonical(t));
        }
    }
};

struct Worker {
    const Pattern &p;
    const Table *tab[max_runs];
    unsigned valid[max_runs+1];
    std::vector<Word> out;

    explicit Worker(const Pattern &pattern) : p(pattern) {}

    // While building a cut, trace the possible next-layer sums
    // through its already emitted segments. A zero mask is impossible
    // on a path to a target, since every target has a self-loop.
    // Disable this pruning at the root to audit all endpoint schedules.
    void emit(int i, int q, Word w, unsigned look) {
        if (i == p.g) { out.push_back(p.canonical(w)); return; }
        for (auto e : tab[i]->from[q]) {
            if ((valid[i+1]>>e.sum)&1) {
                unsigned possible = look ? p.rules.tables[p.span[i]][e.code].reach(look) : 0;
                if (!look || possible) emit(i+1, e.sum, w | (Word(e.code)<<p.shift[i]), possible);
            }
        }
    }

    void expand(Word s, bool first = false) {
        for (int j = 0; j < p.g; ++j) {
            int l = p.span[j];
            tab[j] = first ? &p.rules.outer[l] :
                &p.rules.tables[l][(s>>p.shift[j])&p.mask[j]];
            if (!tab[j]->inputs) return;
        }
        // Keep exactly those sums from which the remaining segments
        // can reach a specified first sum. Multiplicity is retained.
        for (unsigned m = tab[0]->inputs; m; m &= m-1) {
            int a = std::countr_zero(m);
            unsigned r = valid[p.g] = 1u<<a;
            for (int j = p.g-1; j >= 0 && r; --j) {
                unsigned prev = 0;
                for (unsigned u = r; u; u &= u-1)
                    prev |= tab[j]->predecessors[std::countr_zero(u)];
                r = valid[j] = prev;
            }
            if ((r>>a)&1) emit(0, a, 0, first ? 0 : (1u<<(2*p.rules.b-1))-1);
        }
    }
};

struct Stats {
    Count patterns = 0, active = 0, expanded = 0, productive = 0, max_depth = 0;
    void add(const Stats &o) {
        patterns += o.patterns;
        active += o.active;
        expanded += o.expanded;
        productive += o.productive;
        max_depth = std::max(max_depth, o.max_depth);
    }
    void print(const std::string &name) const {
        std::cout << name << ' ' << patterns << ' ' << active << ' ' << expanded
                  << ' ' << productive << ' ' << max_depth << std::endl;
    }
};

Stats exhaust(const Rules &rules, const std::string &bits) {
    Stats s;
    s.patterns = 1;
    // After an overflow the next outer sum is >=1. Each nonoverflow
    // at least doubles it and needs input <= b-1.
    if (bits.find(rules.b == 6 ? "0000" : "00000") != std::string::npos) return s;
    Pattern p(rules, bits);
    Worker root(p);
    root.expand(0, true);
    if (root.out.empty()) return s;
    s.active = 1;
    std::vector<Worker> workers;
    for (int i = 0; i < omp_get_max_threads(); ++i) workers.emplace_back(p);
    // A cut can only be a target if it emits a constant-digit self-loop.
    // Expand first and remember only cuts with a surviving successor.
    // Split each thread's output back into the runs for individual parents.
    // For the largest scans use a bounded transposition table. An
    // eviction may repeat work. A lookup always tests the entire key.
    const bool bounded = bits.size() >= 24;
    std::vector<Word> cache;
    std::unordered_set<Word, Hash> seen;
    auto fresh = [&](Word key) {
        if (!bounded || cache.empty()) {
            bool added = seen.insert(key).second;
            if (bounded && seen.size() == 500000) {
                cache.resize(1u<<26);
                // Empty slots contain zero. The small exact set handles
                // the zero key. Older nonzero keys may be revisited.
            }
            return added;
        }
        Count h = Hash{}(key);
        h = (h^(h>>31))*0xd6e8feb86659fd93ULL;
        auto &slot = cache[(h^(h>>32)) & (cache.size()-1)];
        if (key && slot == key) return false;
        if (!key) return seen.insert(key).second;
        slot = key;
        return true;
    };
    struct Batch { std::vector<std::pair<Word, size_t>> runs; };
    std::vector<Batch> batches(workers.size());
    auto &front = root.out;
    for (Count depth = 1; !front.empty(); ++depth) {
        if (depth%250 == 0)
            std::cerr << bits << ' ' << depth << ' ' << front.size() << ' '
                      << s.expanded << ' ' << s.productive << std::endl;
        if (front.size() > 40000000 || seen.size() > 80000000)
            throw std::runtime_error("resource limit, no decision");
        s.expanded += front.size();
        // Concatenating these contiguous chunks in order gives the
        // same visitation order for every thread count.
        int parts = front.size() > 4096 ? int(workers.size()) : 1;
        #pragma omp parallel for schedule(static) if(parts>1)
        for (int k = 0; k < parts; ++k) {
            auto &w = workers[k];
            for (size_t i = front.size()*k/parts; i < front.size()*(k+1)/parts; ++i) {
                size_t before = w.out.size();
                w.expand(front[i]);
                if (before != w.out.size()) batches[k].runs.emplace_back(front[i], w.out.size());
            }
        }
        front.clear();
        for (size_t k = 0; k < workers.size(); ++k) {
            auto &out = workers[k].out;
            size_t first = 0;
            for (auto [v, stop] : batches[k].runs) {
                if (fresh(v)) {
                    ++s.productive;
                    if (std::find(p.targets.begin(), p.targets.end(), v) != p.targets.end())
                        throw std::runtime_error("bulk reached: "+bits);
                    front.insert(front.end(), out.begin()+first, out.begin()+stop);
                    s.max_depth = depth;
                }
                first = stop;
            }
            out.clear();
            batches[k].runs.clear();
        }
    }
    if (s.expanded >= 100000) s.print(bits);
    return s;
}

// Enumerate exactly the endpoint-viable necklaces. A root pair sum q
// evolves autonomously: with no overflow q' is 2q or 2q+1, with
// overflow it is q%b+1. The cut transition still checks the digits.
struct Endpoints {
    int b, p, growth;
    std::unordered_set<Count> masks;
    bool allowed[20][20][64][32] = {};
    Endpoints(int base, int period, int g) : b(base), p(period), growth(g) {
        for (int a = 1; a <= b; ++a) {
            allowed[a][a][0][0] = true;
            for (int t = 1; t <= p; ++t)
                for (int q = 1; q <= 2*b-2; ++q)
                    for (int n = 0; n <= g; ++n)
                        allowed[a][q][t][n] =
                            (q < b && allowed[a][2*q][t-1][n]) ||
                            (q < b-1 && allowed[a][2*q+1][t-1][n]) ||
                            (q >= b-1 && n && allowed[a][q%b+1][t-1][n-1]);
            visit(a,a,p,g,0);
        }
    }
    void visit(int a,int q,int t,int n,Count m) {
        if (!allowed[a][q][t][n]) return;
        if (!t) {
            Count r=m;
            for (int i=1; i<p; ++i) {
                r=(r>>1)|((r&1)<<(p-1));
                if (r>m) return;
            }
            masks.insert(m);
            return;
        }
        if (t>1 && q<b) visit(a,2*q,t-1,n,m);
        if (t>1 && q<b-1) visit(a,2*q+1,t-1,n,m);
        if (n && q>=b-1) visit(a,q%b+1,t-1,n-1,m|(Count(1)<<(p-t)));
    }
};
int main(int argc, char **argv) try {
    if (argc != 4 && argc != 5)
        throw std::invalid_argument("arguments: base period growth [pattern]");
    Rules rules(std::stoi(argv[1]));
    int p = std::stoi(argv[2]), g = std::stoi(argv[3]);
    if (p < 2 || p > 62 || g <= 0 || g > p/2)
        throw std::invalid_argument("parameters");
    Stats total;
    if (argc == 5) {
        std::string bits = argv[4];
        if (int(bits.size()) != p || std::count(bits.begin(), bits.end(), '1') != g ||
            bits.back() != '1' || bits.find_first_not_of("01") != std::string::npos)
            throw std::invalid_argument("pattern");
        total = exhaust(rules, bits);
    } else {
        static Endpoints endpoints(rules.b, p, g);
        std::vector<Count> masks(endpoints.masks.begin(), endpoints.masks.end());
        std::sort(masks.begin(), masks.end());
        for (Count m : masks) {
            std::string word;
            for (int j = 0; j < p; ++j) word += char('0'+((m>>j)&1));
            total.add(exhaust(rules, word));
        }
        if (total.active != total.patterns) throw std::logic_error("root mismatch");
    }
    total.print("total");
    return 0;
} catch (const std::exception &e) {
    std::cerr << e.what() << std::endl;
    return 1;
}
