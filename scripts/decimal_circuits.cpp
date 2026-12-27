// Short raw circuits for decimal schedules admitting long end matches.
// The two builds share only the traversal. They find the initial cuts and
// the interior transitions in opposite directions, with distinct quotients.
#define main unused_one_run_driver
#ifdef REVERSE_SEGMENTS
#include "audit_one_run_frontiers.cpp"
#else
#include "one_run_frontiers.cpp"
#endif
#undef main
#ifndef WIDE_CUT
#include "search_journal.hpp"
#endif
#include <numeric>
#include <set>
#include <string>
#include <unordered_set>

namespace {
using namespace std;
#ifdef WIDE_CUT
constexpr unsigned cache_bits = 22;
constexpr uint64_t visit_bound = 8000000000ULL;
#else
// The 32-step alternation uses exactly 112 bits. A larger table helps
// avoid recomputing long dead branches. Only full keys are compared.
constexpr unsigned cache_bits = 26;
constexpr uint64_t visit_bound = 80000000000ULL;
#endif
using U = uint64_t;
#ifdef REVERSE_SEGMENTS
using State = Key;
#else
using State = Word;
#endif

int bound(int g) {
    int z = g;
    for (int i = 1; i < g; i++)
        for (int j = 1; i + j <= g; j++)
            z = max(z, lcm(i, j));
    return z;
}
string label(const string &s, State v) {
    string t;
    for (char c : s) {
        int n = c == '1' ? 5 : 2;
        int z = v & ((1 << n) - 1);
        if (z >= (c == '1' ? 22 : 4))
            throw logic_error("bad coordinates");
        t += char('a' + z);
        v >>= n;
    }
    if (v)
        throw logic_error("extra coordinates");
    return t;
}
struct Mix {
    size_t operator()(State x) const {
        U h = U(x) * 0xb7e1e63a90562623ULL + U(x >> 64) * 0x9e3779b97f4a7c15ULL;
#ifdef WIDE_CUT
        h += U(x >> 128) * 0xd6e8feb86659fd93ULL;
#endif
        return h ^ (h >> 33);
    }
};

#ifdef REVERSE_SEGMENTS
struct Inverse {
    Schedule raw, rotations;
    Cursor cursor;
    explicit Inverse(Mask m) : raw(m), rotations(m) { raw.turn = 0; }
    State normalize(State v) const { return rotations.normalize(v); }
    void next(State x, vector<State> &out) {
        out.clear();
        cursor.next.swap(out);
        cursor.expand(x, raw);
        cursor.next.swap(out);
    }
};
// Every last step overflows. Enumerate the actual first low digit and
// the incoming high carries, not an arbitrary initial offset vector.
vector<State> outer(const string &bits) {
    vector<State> result;
    for (int initial = 0; initial < 10; initial++) {
        auto add = [&](auto &&self, int i, int high, int low, State cut, int pos) -> void {
            if (i == int(bits.size())) {
                if (low == initial && high == 1)
                    result.push_back(cut);
                return;
            }
            int q = high + low;
            if (bits[i] == '1') {
                if (q >= 9)
                    self(self, i + 1, 1, q % 10, cut | (State(2 * (q - 9) + q / 10) << pos),
                         pos + 5);
            } else {
                for (int h : {0, 1})
                    if (q + h < 10)
                        self(self, i + 1, q + h, q, cut | (State(2 * h) << pos), pos + 2);
            }
        };
        add(add, 0, 1, initial, 0, 0);
    }
    return result;
}
#else
struct Direct {
    Pattern raw, rotations;
    Worker step;
    State top = 0;
    Direct(const Rules &r, const string &bits) : raw(r, bits), rotations(r, bits), step(raw) {
        raw.rotation = 0;
        int pos = 0;
        for (auto c : bits) {
            top |= State(c == '1' ? 21 : 3) << pos;
            pos += c == '1' ? 5 : 2;
        }
    }
    State normalize(State x) const {
        return min(rotations.canonical(x), rotations.canonical(top - x));
    }
    void next(State x, vector<State> &out) {
        out.clear();
        step.out.swap(out);
        step.expand(x);
        step.out.swap(out);
    }
};
#endif

#ifndef WIDE_CUT
// The exceptional schedule is sixteen identical two-step segments.
// Read them in chronological order for the forward traversal, and in
// reverse order with reversed edges for the audit. A pair of consecutive
// segments gives a necessary mask on both of its ends.
class Alternation {
    struct Link32 {
        unsigned char q, code;
    };
    struct Image {
        unsigned slices[3][128]{};
        void prepare() {
            for (auto &chunk : slices)
                for (unsigned j = 1; j < 128; j++)
                    chunk[j] = chunk[j & (j - 1)] | chunk[j & -j];
        }
        unsigned operator()(unsigned mask) const {
            return slices[0][mask & 127] | slices[1][(mask >> 7) & 127] | slices[2][mask >> 14];
        }
    };
    struct Column32 {
        Image forward, backward;
        unsigned char degree[19]{};
        Link32 arcs[19][12];
        void put(int i, int j, int code) {
            if (degree[i] >= 12 || j < 0 || j > 18 || code < 0 || code >= 88)
                throw logic_error("alternating table");
            arcs[i][degree[i]++] = {static_cast<unsigned char>(j),
                                    static_cast<unsigned char>(code)};
            forward.slices[i / 7][1 << (i % 7)] |= 1u << j;
            backward.slices[j / 7][1 << (j % 7)] |= 1u << i;
        }
    };
    struct Ends {
        unsigned from, to;
    };
    Column32 list[88]{};
    Ends pairs[88][88]{};
    const Column32 *rows[16];
    int shift[16];
    unsigned valid[17];
    static constexpr unsigned all_sums = (1u << 19) - 1;
    void emit(int i, int q, State y, unsigned look, vector<State> &out) {
        if (i == 16) {
            out.push_back(y);
            return;
        }
        const auto &t = *rows[i];
        for (int k = 0; k < t.degree[q]; k++) {
            auto arc = t.arcs[q][k];
            if (!(valid[i + 1] >> arc.q & 1))
                continue;
            unsigned possible = list[arc.code].forward(look);
            // A genuine next column must traverse even this partial
            // segment list. Failure removes only a terminal leaf.
            if (possible)
                emit(i + 1, arc.q, y | (State(arc.code) << shift[i]), possible, out);
        }
    }

  public:
#ifdef REVERSE_SEGMENTS
    Alternation()
#else
    explicit Alternation(const Rules &rules)
#endif
    {
        for (int u = 0; u < 88; u++) {
            for (int i = 0; i < 19; i++) {
#ifdef REVERSE_SEGMENTS
                for (auto a : segments[2][u].incoming[i])
                    list[u].put(i, a.before, a.output);
#else
                for (auto a : rules.tables[2][u].from[i])
                    list[u].put(i, a.sum, a.code);
#endif
            }
            list[u].forward.prepare();
            list[u].backward.prepare();
        }
        for (int i = 0; i < 88; i++)
            for (int j = 0; j < 88; j++)
                pairs[i][j] = {list[i].backward(list[j].backward(all_sums)),
                               list[j].forward(list[i].forward(all_sums))};
    }
    static State normalize(State word) {
        State best = word;
        for (int i = 0; i < 16; i++) {
#ifdef REVERSE_SEGMENTS
            best = max(best, word);
#else
            constexpr State top = ((State(1) << 112) - 1) / 127 * 87;
            best = min(best, min(word, top - word));
#endif
            word = (word >> 7) | ((word & 127) << 105);
        }
        return best;
    }
    static constexpr int index(int i) {
#ifdef REVERSE_SEGMENTS
        return 15 - i;
#else
        return i;
#endif
    }
    void next(State x, vector<State> &out) {
        out.clear();
        unsigned char cells[16];
        Ends edge[8];
        for (int i = 0; i < 16; i++)
            cells[i] = (x >> (7 * index(i))) & 127;
        for (int i = 0; i < 8; i++)
            edge[i] = pairs[cells[2 * i]][cells[2 * i + 1]];
        unsigned choices = all_sums;
        int pivot = 0;
        for (int i = 0; i < 8; i++) {
            unsigned allow = edge[i].from & edge[(i + 7) % 8].to;
            if (!allow)
                return;
            if (popcount(allow) < popcount(choices))
                choices = allow, pivot = 2 * i;
        }
        for (int i = 0; i < 16; i++) {
            int j = (i + pivot) % 16;
            rows[i] = list + cells[j];
            shift[i] = 7 * index(j);
        }
        while (choices) {
            int q = countr_zero(choices);
            choices &= choices - 1;
            unsigned allowed = valid[16] = 1u << q;
            for (int j = 15; j >= 0 && allowed; j--)
                allowed = valid[j] = rows[j]->backward(allowed);
            if (allowed >> q & 1)
                emit(0, q, 0, all_sums, out);
        }
    }
};
#endif

struct Frame {
    State key;
    vector<State> children;
    bool infinite = false;
    unsigned tail = 0;
};

template <class Steps> void test(const string &bits, vector<State> roots, Steps &engine) {
    if (roots.empty())
        throw logic_error("unreachable schedule");
    const int limit = bound(count(bits.begin(), bits.end(), '1'));
    const size_t starts = roots.size();
    // An active vertex cannot also be a cached completion. Only a full-key
    // hit is reused. Eviction merely makes the traversal longer.
    vector<State> done(1 << cache_bits);
    vector<unsigned> distance(done.size());
    unsigned longest = 0;
    unordered_set<State, Mix> active, live;
    set<State> heads;
    vector<Frame> stack;
    stack.reserve(2048);
    stack.push_back({0, std::move(roots)});
    size_t i = 0, height = 0;
    U visits = 0, back = 0, checks = 0;
#ifndef WIDE_CUT
    // The expensive alternation has a deterministic stack. Include the
    // direct-mapped table so a resumed run has exactly the cold visit count.
    namespace journal = lychrel::resume;
    bool restart = !journal::folder.empty();
    auto path32 = journal::folder / "alternating-32.dfs";
    constexpr U batch = 500000000;
    if (restart && filesystem::exists(path32)) {
        journal::Read r(path32);
        r.expect(starts);
        visits = r.get(visit_bound);
        height = r.get(200001);
        i = r.get(height);
        longest = r.get(UINT32_MAX);
        back = r.get(visits);
        r.block(done.data(), done.size());
        r.block(distance.data(), distance.size());
        auto loadKeys = [&](auto &group) {
            for (U n = r.get(10000000); n; n--) {
                State key;
                r.block(&key, 1);
                if (!group.insert(key).second)
                    throw runtime_error("duplicate restart vertex");
            }
        };
        loadKeys(live);
        loadKeys(heads);
        stack.resize(i + 1);
        for (size_t j = 0; j <= i; ++j) {
            auto &f = stack[j];
            r.block(&f.key, 1);
            if (j && !active.insert(f.key).second)
                throw runtime_error("duplicate active key");
            f.tail = r.get(UINT32_MAX);
            f.infinite = bool(r.get(1));
            f.children.resize(r.get(10000000));
            r.block(f.children.data(), f.children.size());
        }
        r.finish();
        cerr << "resuming 32 at " << visits << "\n";
    }
    auto save = [&]() {
        journal::Write w(path32);
        w.put(starts);
        w.put(visits);
        w.put(height);
        w.put(i);
        w.put(longest);
        w.put(back);
        w.block(done.data(), done.size());
        w.block(distance.data(), distance.size());
        auto keys = [&](const auto &group) {
            w.put(group.size());
            for (auto k : group)
                w.block(&k, 1);
        };
        keys(live);
        keys(heads);
        for (size_t j = 0; j <= i; ++j) {
            auto &f = stack[j];
            w.block(&f.key, 1);
            w.put(f.tail);
            w.put(f.infinite);
            w.put(f.children.size());
            w.block(f.children.data(), f.children.size());
        }
        w.commit();
    };
    U lastSaved = visits;
#endif
    for (;;) {
        auto &u = stack[i];
        if (u.children.empty()) {
            if (!i)
                break;
            // A path to an active ancestor can be followed indefinitely.
            // A completed vertex with no such descendant has finite depth.
            if (u.infinite) {
                if (live.size() > 10000000)
                    throw runtime_error("live set budget, undecided");
                live.insert(u.key);
                stack[i - 1].infinite = true;
            } else {
                size_t id = Mix{}(u.key) & (done.size() - 1);
                done[id] = u.key + 1;
                distance[id] = 1 + u.tail;
                longest = max(longest, distance[id]);
                auto &parent = stack[i - 1];
                parent.tail = max(parent.tail, distance[id]);
            }
            active.erase(u.key);
            --i;
            continue;
        }
#ifndef WIDE_CUT
        if (restart && visits - lastSaved == batch) {
            save();
            lastSaved = visits;
        }
#endif
        if (++visits > visit_bound || i > 200000)
            throw runtime_error("search budget, undecided");
        if (visits % 100000000 == 0)
            cerr << bits << " " << visits << " " << height << endl;
        State x = engine.normalize(u.children.back());
        u.children.pop_back();
        size_t id = Mix{}(x) & (done.size() - 1);
        if (done[id] == x + 1) {
            u.tail = max(u.tail, distance[id]);
            continue;
        }
        if (live.contains(x)) {
            u.infinite = true;
            continue;
        }
        if (i + 1 == stack.size())
            stack.emplace_back();
        auto &child = stack[i + 1];
        engine.next(x, child.children);
        if (child.children.empty()) {
            stack[i].tail = max(stack[i].tail, 1u);
            longest = max(longest, 1u);
            continue;
        }
        if (!active.insert(x).second) {
            ++back;
            heads.insert(x);
            stack[i].infinite = true;
            continue;
        }
        child.key = x;
        child.infinite = false;
        child.tail = 0;
        height = max(height, ++i);
    }
    cerr << bits << " live " << live.size() << " heads " << heads.size() << endl;
    for (State x : live) {
        vector<State> out;
        engine.next(x, out);
        cout << "V " << label(bits, x);
        int count = 0;
        for (State y : out)
            if (live.contains(engine.normalize(y))) {
                ++count;
                cout << " " << label(bits, y);
            }
        if (!count)
            throw logic_error("empty live list");
        cout << '\n';
    }
    vector<vector<State>> scratch(limit + 1);
    vector<State> path;
    set<vector<string>> raw;
    for (auto root : heads) {
        auto close = [&](auto &&self, State x) -> void {
            if (++checks > 3000000000ULL)
                throw runtime_error("circuit budget, undecided");
            if (x == root && !path.empty()) {
                int n = int(path.size());
                for (int k = 1; k < n; ++k)
                    if (n % k == 0 && equal(path.begin() + k, path.end(), path.begin())) {
                        n = k;
                        break;
                    }
                vector<string> labels;
                for (int j = 0; j < n; j++)
                    labels.push_back(label(bits, path[j]));
                raw.insert(std::move(labels));
            }
            if (int(path.size()) == limit)
                return;
            auto &out = scratch[path.size()];
            engine.next(x, out);
            path.push_back(x);
            for (auto y : out)
                if (live.contains(engine.normalize(y)))
                    self(self, y);
            path.pop_back();
        };
        close(close, root);
    }
    for (const auto &w : raw) {
        cout << "C";
        for (auto &row : w)
            cout << " " << row;
        cout << '\n';
    }
    cout << "R " << bits << " " << starts << " " << limit << " " << visits << " " << height << " "
         << back << " " << heads.size() << " " << live.size() << " " << longest << " " << checks
         << " " << raw.size() << endl;
}
} // namespace
int main(int argc, char **argv) try {
    if (argc != 1)
        throw invalid_argument("no arguments expected");
#ifndef WIDE_CUT
    lychrel::resume::configure(argv[0]);
#else
    (void)argv;
#endif
    string bits;
#ifdef REVERSE_SEGMENTS
    prepare(10);
#else
    Rules r(10);
#endif
    while (cin >> bits) {
        int p = bits.size(), g = count(bits.begin(), bits.end(), '1');
#ifndef WIDE_CUT
        if (bits != "01010101010101010101010101010101")
            throw invalid_argument("expected the alternating schedule at 32");
#endif
        if (p > 47 || p < 2 || !g || g > p / 2 || bits.back() != '1' ||
            bits.find_first_not_of("01") != string::npos || bits.find("00000") != string::npos)
            throw invalid_argument("invalid schedule");
#ifdef REVERSE_SEGMENTS
        period = p;
        growth = g;
#ifdef WIDE_CUT
        Mask m = 0;
        for (int i = 0; i < p; i++)
            if (bits[i] == '1')
                m |= Mask(1) << i;
        Inverse solve(m);
#else
        Alternation solve;
#endif
        test(bits, outer(bits), solve);
#else
        Direct solve(r, bits);
        Worker first(solve.raw);
        first.expand(0, true);
#ifdef WIDE_CUT
        test(bits, std::move(first.out), solve);
#else
        Alternation ring(r);
        test(bits, std::move(first.out), ring);
#endif
#endif
    }
    if (!cin.eof())
        throw invalid_argument("bad input");
    return 0;
} catch (const exception &e) {
    cerr << e.what() << '\n';
    return 1;
}
