// Eight-step exclusions. The caller omits known positive bases and
// those with shorter returns. Every rejection is by exhaustion. A
// budget stop is an error unless another test completes the exclusion.
#define LYCHRELF_WIDE_JOIN
#include "paired_join.hpp"
#undef LYCHRELF_WIDE_JOIN
#include "exact_buckets.hpp"
#include "search_journal.hpp"
#include "paired_meet.hpp"
#include "return_symmetry.hpp"
#include <array>
#include <map>
#include <memory>
#include <set>
#include <tuple>
#include <unordered_set>

namespace {
using namespace std;
using namespace lychrel::returns;
using lychrel::joins::Center;
using lychrel::joins::Gate;
using lychrel::joins::Group;
using lychrel::outer::Match;

const string alt = "01010101";
using Count = uint64_t;

void require(bool ok, const string &msg) {
    if (!ok)
        throw runtime_error(msg);
}
string flip(string s) {
    for (char &c : s)
        c ^= 1;
    return s;
}
string rotate(const string &s, int i) { return s.substr(i) + s.substr(0, i); }
set<string> orbit(const string &s) {
    set<string> words;
    for (int i = 0; i < 8; i += 2) {
        auto t = rotate(s, i);
        words.insert(t);
        words.insert(flip(t));
    }
    return words;
}
vector<string> words(bool quotient) {
    vector<string> rows;
    for (int m = 0; m < 256; ++m) {
        string s;
        for (int i = 7; i >= 0; --i)
            s += char('0' + ((m >> i) & 1));
        if (!quotient || s == *orbit(s).begin())
            rows.push_back(s);
    }
    return rows;
}
const auto all_carries = words(false);
const auto families = words(true);

struct Stats {
    Count graphs = 0, vertices = 0, edges = 0, gap = 0, outward = 0, flat = 0, quad = 0;
    Count reduced = 0, seams = 0, centers = 0, closed = 0, inaccessible = 0;
    Count pending = 0, large = 0;
    void print(int b) const {
        cout << b << " " << graphs << " " << vertices << " " << edges << " " << gap << " "
             << outward << " " << flat << " " << quad << " " << reduced << " " << seams << " "
             << centers << " " << closed << " " << inaccessible << " " << large << " " << pending
             << endl;
    }
};

// The table stores indices, never hashes in place of keys.
template <class T> struct Queue {
    vector<T> v;
    vector<Id> tbl;
    size_t slot(T x) const {
        K h = K(x);
        if constexpr (sizeof(T) > 8)
            h ^= K(x >> 64) * 0x9e3779b97f4a7c15ULL;
        h = (h ^ (h >> 30)) * 0xbf58476d1ce4e5b9ULL;
        h = (h ^ (h >> 27)) * 0x94d049bb133111ebULL;
        size_t i = (h ^ (h >> 31)) & (tbl.size() - 1);
        while (tbl[i] != none && v[tbl[i]] != x)
            i = (i + 1) & (tbl.size() - 1);
        return i;
    }
    Id add(T x) {
        if (5 * v.size() >= 4 * tbl.size()) {
            tbl.assign(max<size_t>(32, tbl.size() * 2), none);
            for (Id j = 0; j < v.size(); ++j)
                tbl[slot(v[j])] = j;
        }
        Id &i = tbl[slot(x)];
        if (i == none) {
            i = Id(v.size());
            v.push_back(x);
        }
        return i;
    }
};

// Large orbit searches store full keys using a reversible permutation.
// The bucket stores its own high bits implicitly. A visitor never
// compares just a hash. A zero low word is stored separately.
struct Buckets {
    using U = uint32_t;
    struct Block {
        U slot[7] = {};
        U next = 0;
    };
    vector<U> index;
    vector<unique_ptr<Block[]>> pool;
    set<K> zero;
    size_t used = 0, total = 0;
    K mask;
    int width;
    static constexpr int shift = 18;
    static constexpr U count = U(1) << shift;

    explicit Buckets(K bound) : width(bit_width(bound)) {
        if (width < 33 || width > 60)
            throw invalid_argument("large table width");
        mask = (K(1) << width) - 1;
        index.resize(size_t(1) << (width - 32));
    }
    Block &at(U addr) { return pool[addr >> shift][addr & (count - 1)]; }
    bool put(K x) {
        if (x > mask)
            throw logic_error("key width");
        K h = (x ^ (x >> 27)) * 0x9e3779b97f4a7c15ULL & mask;
        h = (h ^ (h >> 24)) * 0xbf58476d1ce4e5b9ULL & mask;
        h ^= h >> 22;
        U tag = h;
        if (tag == 0) {
            auto inserted = zero.insert(x).second;
            total += inserted;
            return inserted;
        }
        U *p = &index[h >> 32];
        while (*p) {
            auto &z = at(*p);
            for (auto &a : z.slot) {
                if (a == tag)
                    return false;
                if (!a) {
                    a = tag;
                    ++total;
                    return true;
                }
            }
            p = &z.next;
        }
        if (++used >= uint64_t(none))
            throw length_error("block limit");
        if ((used >> shift) == pool.size())
            pool.push_back(make_unique<Block[]>(count));
        *p = U(used);
        at(*p).slot[0] = tag;
        ++total;
        return true;
    }
};

struct LongWalk {
    Inward in{alt};
    Outward out{alt};
    bool audit;
    K base;
    LongWalk(int b, bool a) : audit(a), base(b + 2) {
        in.radix(b);
        out.radix(b);
    }
    K code(K key) const {
        K result = (key >> 8) & 255;
        for (int j = 0; j < 4; ++j) {
            int m = in.bits(key, j);
            int v = in.read(key, j) + 1;
            if (m < 1 || m > 3 || v < 0 || K(v) >= base)
                throw logic_error("bad slot");
            result = result * 3 + m - 1;
            result = result * base + v;
        }
        return result;
    }

    char run(const set<K> &goals, K limit, Count &total) {
        K span = base * 3;
        Buckets seen(256 * span * span * span * span - 1);
        Symmetry sym(in);
        deque<K> pending;
        auto put = [&](K raw) {
            K x = sym.canonical(raw);
            if (seen.put(code(x)))
                pending.push_back(x);
        };
        map<K, vector<K>> roots;
        const K mask = in.choices;
        for (auto e : in.edges(0, true, audit))
            sym.each(e.to, [&](K y) { roots[y & ~mask].push_back(y); });
        for (auto k : goals)
            put(k);
        while (!pending.empty()) {
            if (seen.total > limit)
                return '?';
            K x = pending.front();
            pending.pop_front();
            ++total;
            auto it = roots.find(x & ~mask);
            if (it != roots.end())
                for (auto y : it->second)
                    if (meet(y, x, mask))
                        return 'H';
            for (auto y : out.edges(x, audit))
                put(y);
        }
        require(total == seen.total, "bad count");
        return 'O';
    }
};

// At b>4094 four offset fields need more than 48 bits. First
// minimize the 16 carry bits over four rotations and complement.
// Rank those orbits, then minimize the four high offsets among the
// tying actions. The rank and four base-(b+2) slots fit in 64 bits.
// An ordinary pair is always complemented, so no transform and its
// own complement can tie.
struct OrbitCode {
    int cell, field;
    array<int, 65536> action{}, rank;
    array<uint64_t, 65536> label{};
    K span, mask;
    OrbitCode(const Inward &in)
        : cell(in.b + 2), field(in.field), span(K(cell) * cell * cell * cell), mask(in.mask) {
        int cnt = 0;
        rank.fill(-1);
        for (int u = 0; u < 65536; u++) {
            int k = u;
            bool ok = true;
            for (int i = 0; i < 8; i += 2)
                ok &= bool(k & (3 << i));
            if (!ok)
                continue;
            int best = 65536, may = 0;
            for (int i = 0; i < 4; i++) {
                int h = (k & 0xff00) ^ 0xff00;
                h |= ((k & 0x55) << 1) | ((k & 0xaa) >> 1);
                int a = min(k, h);
                if (a < best) {
                    best = a;
                    may = 0;
                }
                if (a == best)
                    may |= 1 << (i + 4 * (a == h));
                k = ((k & 0xfcfc) >> 2) | ((k & 0x303) << 6);
            }
            if (best == u)
                rank[u] = cnt++;
            require(rank[best] >= 0, "unranked mask");
            label[u] = span * rank[best];
            action[u] = may;
        }
        require(Key(cnt) * span <= (Key(1) << 64) && 4 * field < 64, "orbit code overflow");
    }
    K operator()(Key k) const {
        auto low = uint16_t(k);
        K rest = K(k >> 16);
        K a = ~K(0), bound = (K(1) << (4 * field)) - 1;
        K both = cell - 1;
        both = (both << field) | both;
        both = (both << (field * 2)) | both;
        for (int v = action[low]; v; v &= v - 1) {
            int j = countr_zero(unsigned(v));
            K h = j < 4 ? rest : both - rest;
            int x = (j % 4) * field;
            h = ((h >> x) | (h << (4 * field - x))) & bound;
            a = min(a, h);
        }
        if (!action[low])
            throw logic_error("empty carry slot");
        a = (((a >> (3 * field)) * cell + ((a >> (2 * field)) & mask)) * cell +
             ((a >> field) & mask)) *
                cell +
            (a & mask);
        if (a >= span)
            throw logic_error("bad offset");
        return label[low] + a;
    }
};

// A saved part records the exact keys popped during one interval and
// the complete queue at its end. Only the last queue is inserted on
// restart. This stores each visited key once, even on a long traversal.
struct Trail {
    static constexpr Count batch = 200000000;
    string prefix;
    unique_ptr<lychrel::resume::Write> out;
    vector<K> buffer;
    Count part = 0;
    explicit Trail(int b, bool audit, const set<Key> &goals) {
        if (lychrel::resume::folder.empty())
            return;
        lychrel::resume::Check h;
        for (auto g : goals)
            h.add(&g, sizeof g);
        prefix = (lychrel::resume::folder /
                  (to_string(b) + (audit ? "-p-" : "-i-") + to_string(h.sum) + "-"))
                     .string();
    }
    string file() const { return prefix + to_string(part) + ".bfs"; }
    bool restore(lychrel::ExactBuckets &seen, deque<Key> &pending, const OrbitCode &code,
                 Count &total) {
        if (prefix.empty())
            return false;
        while (filesystem::exists(file())) {
            lychrel::resume::Read r(file());
            r.expect(part);
            r.expect(batch);
            buffer.resize(65536);
            for (Count i = 0; i < batch; i += buffer.size()) {
                auto n = min<Count>(batch - i, buffer.size());
                r.block(buffer.data(), n);
                for (size_t j = 0; j < n; j++)
                    if (!seen.put(buffer[j]))
                        throw runtime_error("duplicate restart key");
            }
            buffer.clear();
            pending.resize(r.get(30000000));
            for (auto &x : pending)
                r.block(&x, 1);
            r.finish();
            total += batch;
            ++part;
            cerr << "restored " << total << " exterior keys\n";
        }
        for (auto k : pending)
            if (!seen.put(code(k)))
                throw runtime_error("invalid restart queue");
        return part != 0;
    }
    void record(K x) {
        if (!out) {
            out = make_unique<lychrel::resume::Write>(file());
            out->put(part);
            out->put(batch);
        }
        buffer.push_back(x);
        if (buffer.size() == 65536)
            flush();
    }
    void flush() {
        out->block(buffer.data(), buffer.size());
        buffer.clear();
    }
    void checkpoint(const deque<Key> &pending) {
        flush();
        out->put(pending.size());
        for (auto k : pending)
            out->block(&k, 1);
        out->commit();
        out.reset();
        ++part;
    }
    void complete() {
        if (!out)
            return;
        out.reset();
        filesystem::remove(file() + ".partial");
    }
};

char wideReverse(int b, bool audit, const set<Key> &goals, Count &total) {
    Inward in(alt);
    in.radix(b);
    Outward out(alt);
    out.radix(b);
    OrbitCode key(in);
    CutSymmetry<Key> sym(in);
    lychrel::ExactBuckets seen;
    deque<Key> pending;
    auto add = [&](Key k) {
        if (seen.put(key(k)))
            pending.push_back(k);
    };
    map<Key, vector<Key>> roots;
    for (auto edge : in.edges(0, true, audit)) {
        sym.each(edge.to, [&](Key x) { roots[x & ~in.choices].push_back(x); });
    }
    Trail trail(b, audit, goals);
    if (!trail.restore(seen, pending, key, total)) {
        for (auto g : goals)
            add(g);
    }
    while (!pending.empty()) {
        if (total >= 5200000000ULL)
            return '?';
        if ((++total) % 100000000 == 0)
            cerr << b << " exterior " << total << " " << pending.size() << "\n";
        Key k = pending.front();
        pending.pop_front();
        auto it = roots.find(k & ~in.choices);
        if (it != roots.end())
            for (auto x : it->second)
                if (meet(x, k, in.choices))
                    return 'H';
        for (auto e : out.edges(k, audit))
            add(e);
        if (!trail.prefix.empty()) {
            trail.record(key(k));
            if (total % Trail::batch == 0)
                trail.checkpoint(pending);
        }
    }
    trail.complete();
    return 'O';
}

// The queue can revisit a cut. Only equal keys may suppress work.
// Store a sparse set of complete keys permanently and remember the
// last four keys in each cache line. A collision only evicts a key.
// Every 2048th level is permanent, so a walk surviving indefinitely
// would require infinitely many different keys from a finite set.
struct SparseFrontier {
    struct Hash {
        size_t operator()(Key x) const {
            uint64_t a = uint64_t(x) ^ uint64_t(x >> 64) * 0x283a767271515267ULL;
            a = (a ^ (a >> 30)) * 0xbf58476d1ce4e5b9ULL;
            a = (a ^ (a >> 27)) * 0x94d049bb133111ebULL;
            return a ^ (a >> 31);
        }
    };
    using Line = array<Key, 4>;
    vector<Line> recent = vector<Line>(1 << 18);
    unordered_set<Key, Hash> pinned;
    deque<Key> pending;
    Count level = 0, left = 0, visits = 0;

    void add(Key k) {
        auto h = Hash{}(k);
        auto &line = recent[(h >> 24) & (recent.size() - 1)];
        auto tag = k + 1;
        if (tag && (line[0] == tag || line[1] == tag || line[2] == tag || line[3] == tag))
            return;
        line = {tag, line[0], line[1], line[2]};
        // The denser prefix catches early mergers before their descendants fan out.
        size_t mask = visits < 64000000 ? 63 : 2047;
        if ((visits < 100000 || level % 2048 == 0 || (h & mask) == 0) && !pinned.insert(k).second)
            return;
        pending.push_back(k);
    }

    Key pop() {
        if (!left) {
            left = pending.size();
            ++level;
        }
        --left;
        ++visits;
        Key k = pending.front();
        pending.pop_front();
        return k;
    }
};

char sparseReverse(int b, bool audit, const set<Key> &goals, Count &total) {
    Inward in(alt);
    in.radix(b);
    Outward out(alt);
    out.radix(b);
    CutSymmetry<Key> sym(in);
    SparseFrontier q;
    map<Key, vector<Key>> roots;
    for (auto edge : in.edges(0, true, audit))
        sym.each(edge.to, [&](Key x) { roots[x & ~in.choices].push_back(x); });
    for (auto t : goals)
        q.add(sym.canonical(t));
    while (!q.pending.empty()) {
        if (q.visits && q.visits % 1000000000 == 0)
            cerr << b << " outer " << q.visits << " queue " << q.pending.size() << "\n";
        if (q.visits >= 50000000000ULL || q.pending.size() > 25000000)
            return '?';
        Key k = q.pop();
        auto it = roots.find(k & ~in.choices);
        if (it != roots.end())
            for (auto x : it->second)
                if (meet(x, k, in.choices))
                    return 'H';
        for (auto e : out.edges(k, audit))
            q.add(sym.canonical(e));
    }
    total += q.visits;
    return 'O';
}

// Groups L,O,H,O need more than 32 bits in the extended interval.
// For the alternating carry both orientations have the same root.
Count sparseCenter(int b) {
    Center first(b, alt, alt, 0), second(b, alt, alt, 1);
    const auto &g = first.cols.at(0);
    for (const auto *c : {&first, &second}) {
        require(c->cols.size() == 2, "center shape");
        for (const auto &part : c->cols)
            require(part.nodes.at(0).x == g.nodes.at(0).x, "center rotation");
    }
    SparseFrontier q;
    auto add = [&](Key x, Key y) {
        if (x > y)
            swap(x, y);
        require(!(y >> 64), "center field");
        q.add(x | (y << 64));
    };
    add(g.nodes[0].x, g.nodes[0].x);
    vector<Key> left;
    while (!q.pending.empty()) {
        if (q.visits && q.visits % 1000000000 == 0)
            cerr << b << " gap " << q.visits << " queue " << q.pending.size() << "\n";
        if (q.visits >= 50000000000ULL || q.pending.size() > 25000000)
            throw runtime_error("incomplete wide center");
        auto key = q.pop();
        auto x = g.inspect(uint64_t(key)), y = g.inspect(key >> 64);
        if (x.final == y.demand && y.final == x.demand)
            throw runtime_error("viable wide center");
        left.clear();
        auto take = [&](Key u) { left.push_back(u); };
        g.undo(take, x, 3, y.demand, 0);
        if (left.empty())
            continue;
        auto join = [&](Key v) {
            for (auto u : left)
                add(u, v);
        };
        g.undo(join, y, 3, x.demand, 0);
    }
    return q.visits;
}

// The initial parity only rotates by two steps for this repeated
// two-bit carry. Check the initial state in both orientations.
Count longCenter(int b, const string &c) {
    Center first(b, alt, c, 0), second(b, alt, c, 1);
    auto &g = first.cols[0];
    require(c == "01010101" && first.cols.size() == 2 && second.cols.size() == 2, "center shape");
    for (const auto *ctr : {&first, &second})
        for (const auto &col : ctr->cols)
            require(col.nodes[0].x == g.nodes[0].x, "center rotation");
    lychrel::ExactBuckets seen;
    deque<uint64_t> pending;
    auto add = [&](uint64_t x, uint64_t y) {
        if (x > y)
            swap(x, y);
        if (y >> 32)
            throw logic_error("center slot");
        auto key = x | (y << 32);
        if (seen.put(key))
            pending.push_back(key);
    };
    add(g.nodes[0].x, g.nodes[0].x);
    Count total = 0;
    vector<uint64_t> left;
    while (!pending.empty()) {
        if (++total > 650000000)
            throw runtime_error("incomplete center");
        uint64_t key = pending.front();
        pending.pop_front();
        auto x = g.inspect(uint32_t(key)), y = g.inspect(key >> 32);
        if (x.final == y.demand && y.final == x.demand)
            throw runtime_error("viable center");
        left.clear();
        auto take = [&](uint64_t u) { left.push_back(u); };
        g.undo(take, x, 3, y.demand, 0);
        if (left.empty())
            continue;
        auto join = [&](uint64_t v) {
            for (auto u : left)
                add(u, v);
        };
        g.undo(join, y, 3, x.demand, 0);
    }
    return total;
}

template <class Record> struct Test {
    using K = Record;
    using Symmetry = CutSymmetry<K>;
    int b;
    bool audit;
    Id limit;
    Stats stats{};
    void reject(bool ok, const string &why) const { require(ok, to_string(b) + " " + why); }

    // Unrestricted exterior graphs, with no symmetry. Every possible
    // primitive length is <= growth for growth at most four. For g<=2
    // a large graph may instead use the exact target search below.
    bool graph(const string &bits, int g, bool canUseTriple) {
        Inward in(bits);
        in.radix(b);
        Queue<K> q;
        vector<Id> edge, pos = {0};
        // Legal nonroot cuts have nonzero overflow masks.
        q.add(0);
        for (Id i = 0; i < q.v.size(); ++i) {
            if ((g <= 2 && q.v.size() > 5000) || (canUseTriple && q.v.size() > 250000))
                return false;
            reject(q.v.size() <= limit, bits + " incomplete exterior");
            for (auto e : in.edges(q.v[i], i == 0, audit)) {
                reject(e.to != 0 && K(e.to) == e.to, "exterior key");
                edge.push_back(q.add(K(e.to)));
            }
            reject(edge.size() < none, "edge bound");
            pos.push_back(Id(edge.size()));
        }
        // A shortest closed walk of length <=g can start at its
        // smallest vertex. Stop at the first repeated initial vertex.
        for (Id i = 1; i < q.v.size(); ++i) {
            auto closed = [&](auto &&self, Id x, int left) -> bool {
                for (Id k = pos[x]; k < pos[x + 1]; ++k) {
                    Id t = edge[k];
                    if (t == i || (t > i && left > 1 && self(self, t, left - 1)))
                        return true;
                }
                return false;
            };
            if (closed(closed, i, g)) {
                if (g <= 2)
                    return false;
                reject(false, bits + " short cycle");
            }
        }
        stats.graphs++;
        stats.vertices += q.v.size();
        stats.edges += edge.size();
        return true;
    }

    // With g=3 a neutral outer region would leave a central constant
    // digit d with n | 255d and gcd(n,255) | d. When the arithmetic
    // test allows it, include every neutral carry target. A single
    // triple uses all three axes, with the other two sums equal.
    void three(const string &s) {
        int n = b - 1, M = gcd(n, 255);
        Inward in(s);
        Outward out(s);
        in.radix(b);
        out.radix(b);
        auto roots = in.edges(0, true, audit);
        Queue<K> q;
        vector<I> flat;
        middles(flat, n, 8, 3, audit);
        for (int d : flat)
            q.add(in.stable(d));
        if (gcd(M, n / M) > 1) {
            Match m(s);
            m.in.radix(b);
            for (const auto &c : all_carries)
                q.add(m.tail(c));
        }
        for (int D = 1; D < 3 * n; D++) {
            if (255 * D % n || D % M)
                continue;
            for (int a = max(0, D - 2 * n); a <= min(n, D); a++) {
                if (3 * a == D)
                    continue;
                for (int j = 0; j < 3; j++) {
                    auto key = triple(in, D, a, j);
                    if (key)
                        q.add(key);
                }
            }
        }
        for (Id i = 0; i < q.v.size(); ++i) {
            reject(q.v.size() <= limit, s + " incomplete triple");
            auto k = q.v[i];
            for (auto e : roots)
                reject(!meet(e.to, k, in.choices), s + " reachable triple");
            for (K x : out.edges(k, audit))
                q.add(x);
        }
        stats.outward += q.v.size();
    }
    K triple(const Inward &in, int D, int a, int j) const {
        int m = a, sum = D, axis = j;
        K key = 0;
        for (int i = 0; i < 8; i++) {
            if (3 * m == sum)
                return 0;
            int q[3], c[4] = {}, y[3];
            for (int t = 0; t < 3; t++) {
                q[t] = t == axis ? 2 * m : sum - m;
                c[0] = (q[t] + c[0]) / b;
            }
            for (int t = 0; t < 3; t++) {
                y[t] = (q[t] + c[t]) % b;
                c[t + 1] = (q[t] + c[t]) / b;
            }
            reject(c[3] == c[0], "triple carry");
            if (in.index[i] < 0)
                key |= in.plain(i, c[0], c[2 * axis % 3 + 1]);
            else {
                int u = (2 * axis + 1) % 3;
                key |= in.slot(in.index[i], q[u] - b * c[u + 1] + c[0], 1 << c[0]);
                axis = (axis + 2) % 3;
            }
            m = y[axis];
            sum = y[0] + y[1] + y[2];
        }
        return m == a && sum == D && j == axis ? key : 0;
    }

    void small(const string &bits, int g) {
        Search run(bits);
        middles(run.digits, b - 1, 8, g, audit);
        auto ans = run.solve(b, limit, audit);
        reject(ans.kind == 'I' || ans.kind == 'O', bits + " one-run " + ans.kind);
        if (g == 1)
            return;
        Match outer(bits);
        auto target = all_carries;
        if (b > 8191 && bits == "00010001") {
            // A failed small center in both width parities removes
            // the carry target. A cap or a hit keeps it in the set.
            erase_if(target, [&](const string &carry) {
                for (int i = 0; i < 2; i++) {
                    Center ctr(b, bits, carry, i);
                    if (ctr.solve(min(limit, Id(20000))) != -1)
                        return false;
                }
                stats.gap++;
                return true;
            });
        }
        while (!target.empty()) {
            char status = outer.run(b, target, limit, audit);
            stats.outward += outer.left.keys.size() + outer.right.keys.size();
            if (status == 'I' || status == 'O')
                return;
            reject(status == 'H', bits + " incomplete reachability");
            auto c = outer.root;
            for (int i = 0; i < 2; i++) {
                Center ctr(b, bits, c, i);
                int k = ctr.solve(limit);
                reject(k == -1, bits + " two-run " + c + " " + to_string(i) + " " + to_string(k));
            }
            stats.gap++;
            auto it = find(target.begin(), target.end(), c);
            reject(it != target.end(), "carry selection");
            target.erase(it);
        }
    }

    // Closed eight-step exterior profiles in a single four-digit block.
    // Axis is the high residue opposite low residue zero.
    K four(const Inward &in, int a, int D) const {
        int q[4] = {a, D - a, D - a, a}, axis = 3;
        Key key = 0;
        for (int t = 0; t < 8; ++t) {
            if (q[0] == q[1] && q[0] == q[2] && q[0] == q[3])
                return 0;
            int h = 0;
            for (auto x : q)
                h = (x + h) / b;
            int c[5] = {h}, y[4];
            for (int i = 0; i < 4; i++) {
                y[i] = (q[i] + c[i]) % b;
                c[i + 1] = (q[i] + c[i]) / b;
            }
            if (c[4] != h)
                reject(false, "quad carry");
            if (t % 2) {
                axis = (axis + 1) % 4;
                key |= in.slot(t / 2, q[axis] - b * c[axis + 1] + h, 1 << h);
            } else
                key |= in.plain(t, h, c[axis + 1]);
            for (int i = 0; i < 4; i++)
                q[i] = y[i] + y[(axis + 4 - i) % 4];
        }
        return q[0] == a && q[1] == D - a && q[2] == D - a && q[3] == a ? K(key) : 0;
    }

    // Exhaustion from one side suffices. The actual roots are expanded
    // before quotienting. Inverse products must match the entire mask of
    // some rotated or complemented first edge simultaneously.
    char walk(const set<K> &goals, bool forward, Id budget) {
        Inward in(alt);
        in.radix(b);
        Outward out(alt);
        out.radix(b);
        Symmetry sym(in);
        Queue<K> q;
        const K mask = in.choices;
        map<K, vector<K>> roots;
        for (auto e : in.edges(0, true, audit)) {
            if (forward)
                q.add(sym.canonical(e.to));
            else
                sym.each(e.to, [&](K y) { roots[y & ~mask].push_back(y); });
        }
        if (!forward)
            for (auto k : goals)
                q.add(k);
        for (Id i = 0; i < q.v.size(); ++i) {
            if (q.v.size() > budget)
                return '?';
            K x = q.v[i];
            stats.outward++;
            if (forward) {
                if (goals.contains(x))
                    return 'H';
                for (auto e : in.edges(x, false, audit))
                    q.add(sym.canonical(e.to));
            } else {
                auto it = roots.find(x & ~mask);
                if (it != roots.end())
                    for (auto y : it->second)
                        if (meet(y, x, mask))
                            return 'H';
                for (auto y : out.edges(x, audit))
                    q.add(sym.canonical(y));
            }
        }
        return forward ? 'I' : 'O';
    }

    char exterior(const set<K> &goals, Id budget) {
        if (goals.empty())
            return 'N';
        for (auto [fw, cap] : {pair{true, Id(1000)}, pair{false, Id(40000)}, pair{true, Id(180000)},
                               pair{false, Id(900000)}, pair{true, Id(3300000)},
                               pair{false, budget}, pair{true, budget}}) {
            if (cap > budget)
                continue;
            auto status = walk(goals, fw, cap);
            if (status != '?')
                return status;
        }
        return '?';
    }

    void one() {
        int n = b - 1;
        Inward in(alt);
        in.radix(b);
        Symmetry sym(in);
        for (int mode = 0; mode < 2; mode++) {
            set<K> targets;
            if (mode == 0) {

                vector<I> digits;
                middles(digits, n, 8, 4, audit);
                stats.flat = digits.size();
                for (int d : digits)
                    targets.insert(sym.canonical(in.stable(d)));
            } else {
                for (int D = 0; D <= 4 * n; D++) {
                    if (255 * D % n != 0 || D % gcd(n, 255) != 0)
                        continue;
                    for (int a = max(0, D - 2 * n); a <= min(D, 2 * n); a++) {
                        if (auto k = four(in, a, D)) {
                            stats.quad++;
                            targets.insert(sym.canonical(k));
                        }
                    }
                }
            }
            bool deep = b == 1676 || b == 4336 || b == 4376 || b == 6359 || b == 6401 ||
                        b == 7176 || b == 7326 || b == 7926;
            char status;
            if (b > 8191 && !targets.empty()) {
                if constexpr (sizeof(K) > 8) {
                    status = exterior(targets, limit);
                    if (status == '?')
                        status = sparseReverse(b, audit, targets, stats.large);
                } else
                    throw logic_error("expected a wide cut");
            } else
                status = deep && !mode ? large(targets) : exterior(targets, limit);
            reject(status == 'N' || status == 'I' || status == 'O',
                   string(mode ? "quad " : "flat ") + status);
        }
    }

    // At slope one mark one overflow as L. Its gate fixes the incoming
    // sum. Solve the remaining seven gates backwards. Only removing the
    // single self-loop at the root is allowed; every departure must die.
    bool seam(const string &carry, int j, Id cap) {
        string c = rotate(carry, 2 * j + 1);
        vector<Gate> gates;
        for (int i = 0; i < 8; i++)
            gates.push_back({i == 0 ? Gate::L : i % 2 ? Gate::O : Gate::H, b});
        Group g(b, gates);
        K root = 0;
        for (int i = 0; i < 8; i++)
            root |= K(g.gate[i].neutral(c[i] - '0')) << g.pos[i];
        vector<K> queue{root};
        int loops = 0;
        for (Id i = 0; i < queue.size(); ++i) {
            if (queue.size() > cap)
                return false;
            auto k = g.inspect(queue[i]);
            auto emit = [&](K x) {
                if (!i && x == root)
                    loops++;
                else
                    queue.push_back(x);
            };
            g.undo(emit, k, 7, k.demand, 0);
        }
        reject(loops == 1, "neutral loop");
        stats.seams += queue.size();
        return true;
    }

    // For the central gap use two groups L,O,H,O. They have the same
    // gates; exchanging their positions preserves all images and all caps.
    char center(const string &c, int parity, Id cap) {
        Center ctr(b, alt, c, parity);
        auto &g = ctr.cols[0];
        auto pack = [](K x, K y) -> Key {
            if (x > y)
                swap(x, y);
            if (Key(y) >> 64)
                throw logic_error("center half");
            return x | (Key(y) << 64);
        };
        Queue<Key> q;
        q.add(pack(g.nodes[0].x, ctr.cols[1].nodes[0].x));
        vector<K> left;
        for (Id i = 0; i < q.v.size(); ++i) {
            if (q.v.size() > cap)
                return '?';
            stats.centers++;
            auto x = g.inspect(uint64_t(q.v[i])), y = g.inspect(uint64_t(q.v[i] >> 64));
            if (x.final == y.demand && y.final == x.demand)
                return 'H';
            left.clear();
            auto take = [&](K u) { left.push_back(u); };
            g.undo(take, x, 3, y.demand, 0);
            if (left.empty())
                continue;
            auto join = [&](K v) {
                for (auto u : left)
                    q.add(pack(u, v));
            };
            g.undo(join, y, 3, x.demand, 0);
        }
        return 'N';
    }

    bool impossible(const string &c, Id cap) {
        for (int j = 0; j < 4; j++) {
            if (seam(c, j, cap)) {
                return center(c, 0, cap) == 'N' && center(c, 1, cap) == 'N';
            }
        }
        return false;
    }

    char large(const set<K> &targets) {
        reject(!targets.empty() && !stats.large, "missing or duplicate large job");
        LongWalk search(b, audit);
        if constexpr (sizeof(K) == 8)
            return search.run(targets, 2250000000ULL, stats.large);
        else
            return wideReverse(b, audit, targets, stats.large);
    }

    // A negative result from either side is enough. Only an
    // exhausted center in *both* parities eliminates a carry.
    void broadNeutral(const string &c, const set<K> &target) {
        if constexpr (sizeof(K) > 8) {
            auto status = exterior(target, min(limit, Id(40000)));
            // A short center exclusion can save billions of reverse visits.
            // In particular, a very large exterior need not admit a center.
            if (status == '?' || status == 'H') {
                if (impossible(c, min(limit, Id(320000)))) {
                    ++stats.closed;
                    return;
                }
                if (status == '?')
                    status = exterior(target, min(limit, Id(3500000)));
                if (status == '?' || status == 'H') {
                    if (impossible(c, limit)) {
                        ++stats.closed;
                        return;
                    }
                    if (status == '?')
                        status = exterior(target, limit);
                }
            }
            if (status == '?')
                status = sparseReverse(b, audit, target, stats.large);
            if (status == 'H' && c == alt && seam(c, 0, limit)) {
                stats.centers += sparseCenter(b);
                ++stats.closed;
                return;
            }
            reject(status == 'I' || status == 'O', "wide neutral " + c + " " + status);
            ++stats.inaccessible;
        } else
            throw logic_error("expected a wide cut");
    }

    void neutral() {
        Match m(alt);
        m.in.radix(b);
        Symmetry sym(m.in);
        for (const auto &c : families) {
            if ((b == 4418 || b == 6458) && c == "01010101") {
                reject(seam(c, 0, limit), "long center seam");
                stats.centers += longCenter(b, c);
                ++stats.closed;
                continue;
            }
            if ((b == 2667 && c == "00110011") || (b == 6407 && c == "00101101")) {
                reject(large({sym.canonical(m.tail(c))}) == 'O', "large neutral");
                ++stats.inaccessible;
                continue;
            }
            if (impossible(c, 5000)) {
                ++stats.reduced;
                continue;
            }
            set<K> target{sym.canonical(m.tail(c))};
            if (b > 8191) {
                broadNeutral(c, target);
                continue;
            }
            auto status = exterior(target, min(limit, Id(200000)));
            if (status == '?' || status == 'H') {
                if (impossible(c, 320000)) {
                    stats.closed++;
                    continue;
                }
                if (status == '?')
                    status = exterior(target, min(limit, Id(3500000)));
                if (status == '?' || status == 'H') {
                    if (impossible(c, min(limit, Id(6800000)))) {
                        stats.closed++;
                        continue;
                    }
                    if (status == '?')
                        status = exterior(target, limit);
                    if (status == '?' || status == 'H') {
                        if (impossible(c, limit)) {
                            stats.closed++;
                            continue;
                        }
                    }
                }
            }
            reject(status == 'I' || status == 'O', "neutral " + c + " " + status);
            stats.inaccessible++;
        }
    }

    void run() {
        reject(17 <= b && b <= 32767, "base");
        for (auto &s : all_carries) {
            int g = count(s.begin(), s.end(), '1');
            if (!g || g > 4 || s == alt)
                continue;
            bool first = true;
            for (int i = 1; i < 8; i++)
                if (rotate(s, i) < s)
                    first = false;
            if (!first)
                continue;
            bool viaTriple = g == 3 && b > 8191 && (s == "00010101" || s == "00100101");
            if (g == 3 && s == "00010101" && b == 3217) {
                three(s);
                continue;
            }
            if (!graph(s, g, viaTriple)) {
                if (viaTriple)
                    three(s);
                else
                    small(s, g);
            }
        }
        // Unequal widths one and three are excluded by reflection.
        one();
        neutral();
        stats.pending = families.size() - stats.reduced - stats.closed - stats.inaccessible;
        reject(stats.pending == 0, "missing carry");
    }
};
} // namespace

int main(int argc, char **argv) try {
    if (argc != 3)
        throw invalid_argument("use interval|packed and a positive limit");
    lychrel::resume::configure(argv[0]);
    string mode = argv[1];
    auto limit = stoll(argv[2]);
    require((mode == "interval" || mode == "packed") && limit >= 5000 && limit <= 300000000,
            "arguments");
    int b;
    while (cin >> b) {
        auto go = [&]<class Record>() {
            Test<Record> job{b, mode == "packed", Id(limit)};
            job.run();
            job.stats.print(b);
        };
        if (b <= 4094)
            go.operator()<K>();
        else
            go.operator()<Key>();
    }
    require(cin.eof(), "truncated job");
    return 0;
} catch (const exception &e) {
    cerr << e.what() << "\n";
    return 1;
}
