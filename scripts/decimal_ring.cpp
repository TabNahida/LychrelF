// Exhaust the alternating exterior in decimal. Every discarded repeat
// of a productive cut is retested in the original (unquotiented) graph.
#define main one_run_main
#include "one_run_frontiers.cpp"
#undef main
#include "decimal_strips.hpp"
#include <chrono>

#include <atomic>
#include <set>
namespace {
using namespace std;
constexpr int L = 7, N = 19, codes = 88;
using M = unsigned;
struct Row {
    struct Edge {
        int next, code;
    };
    M forward[3][128]{}, inverse[3][128]{}, targets = 0, sources = 0;
    int deg[N]{};
    Edge e[N][10];
    M apply(M x) const {
        return forward[0][x & 127] | forward[1][(x >> 7) & 127] | forward[2][x >> 14];
    }
    M prev(M x) const {
        return inverse[0][x & 127] | inverse[1][(x >> 7) & 127] | inverse[2][x >> 14];
    }
    void init(const Table &t) {
        for (int i = 0; i < N; i++) {
            for (auto y : t.from[i]) {
                if (deg[i] >= 10 || y.code < 0 || y.code >= codes || y.sum < 0 || y.sum >= N)
                    throw runtime_error("size");
                targets |= M(1) << y.sum;
                sources |= M(1) << i;
                e[i][deg[i]++] = {y.sum, y.code};
            }
        }
        for (int i = 0; i < 3; i++)
            for (int j = 0; j < 128; j++) {
                forward[i][j] = t.image[i][j];
                for (int a = 0; a < 7; a++)
                    if (j >> a & 1)
                        if (7 * i + a < N)
                            inverse[i][j] |= t.predecessors[7 * i + a];
            }
    }
};
Row tbl[codes];
struct Adj {
    M src, dst;
};
Adj dual[codes][codes];
void setup(Rules &r) {
    for (int i = 0; i < codes; i++)
        tbl[i].init(r.tables[2][i]);
    for (int i = 0; i < codes; i++)
        for (int j = 0; j < codes; j++)
            dual[i][j] = {tbl[i].prev(tbl[j].sources), tbl[j].apply(tbl[i].targets)};
}
// Each adjacent pair filters the possible sums at both ends.
// Start at a boundary with few candidates. Each actual closed walk
// survives this test and the one-step look-ahead.
template <int K> struct Solve {
    vector<Word> out;
    const Row *rows[K];
    M valid[K + 1];
    int indexes[K];

    void emit(int i, int q, Word w, M allowed) {
        if (i == K) {
            out.push_back(w);
            return;
        }
        const auto &t = *rows[i];
        for (int j = 0; j < t.deg[q]; j++) {
            auto [v, c] = t.e[q][j];
            if (!(valid[i + 1] >> v & 1))
                continue;
            auto support = tbl[c].apply(allowed);
            if (support)
                emit(i + 1, v, w | (Word(c) << indexes[i]), support);
        }
    }
    void expand(Word key) {

        unsigned char code[K];
        for (int i = 0; i < K; i++)
            code[i] = (key >> (L * i)) & 127;
        Adj masks[K / 2];
        for (int i = 0; i < K / 2; i++)
            masks[i] = dual[code[i * 2]][code[i * 2 + 1]];
        int at = 0;
        M seed = (1u << N) - 1;
        for (int i = 0; i < K / 2; i++) {
            M v = masks[i].src & masks[(i + K / 2 - 1) % (K / 2)].dst;
            if (!v)
                return;
            if (popcount(v) < popcount(seed)) {
                seed = v;
                at = i * 2;
            }
        }
        for (int i = 0; i < K; i++) {
            int j = (i + at) % K;
            indexes[i] = j * L;
            rows[i] = &tbl[code[j]];
        }

        for (M x = seed; x; x &= x - 1) {
            int q = countr_zero(x);
            M r = valid[K] = 1u << q;
            for (int i = K - 1; i >= 0 && r; i--)
                r = valid[i] = rows[i]->prev(r);
            if (r >> q & 1)
                emit(0, q, 0, (1u << N) - 1);
        }
    }
};
auto start = chrono::steady_clock::now();
double elapsed() { return chrono::duration<double>(chrono::steady_clock::now() - start).count(); }
template <int K> Word canon(Word s) {
    constexpr int W = K * L;
    constexpr Word mask = ((Word(1) << W) - 1) / 127 * 87;
    Word best = s;
    for (int i = 0; i < K; i++) {
        best = min(best, min(s, mask - s));
        s = (s >> L) | ((s & 127) << (W - L));
    }
    return best;
}

constexpr int bins = 1 << 24;
vector<Word> seen;
atomic_flag guard[65536]{};
template <int K> struct Status {
    set<Word> checking;
    long long dup = 0;
    bool taken(Word v) {
        v = canon<K>(v);
        auto h = Hash{}(v);
        h = (h ^ (h >> 31)) * 0xd6e8feb86659fd93ULL;
        int id = (h ^ (h >> 32)) & (bins - 1);
        auto &lock = guard[id & 65535];
        while (lock.test_and_set(memory_order_acquire)) {
        }
        bool ok = seen[id] == v + 1;
        seen[id] = v + 1;
        lock.clear(memory_order_release);
        if (ok) {
            checking.insert(v);
            dup++;
        }
        return ok;
    }
};
template <int K> void prove(Rules &rules) {
    static_assert(K % 2 == 0 && K * L < 128);
    string bits;
    for (int i = 0; i < K; ++i)
        bits += "01";
    Pattern p(rules, bits);
    p.rotation = 0;
    Worker root(p);
    root.expand(0, true);
    vector<Word> v = root.out;
    if (v.empty())
        throw logic_error("no exterior");
    auto starts = v.size();
    seen.resize(bins);
    const int threads = omp_get_max_threads();
    vector<Solve<K>> workers(threads);
    vector<Status<K>> status(threads);
    Count work = 0;
    for (int depth = 1; !v.empty(); depth++) {
        if (depth > 100000 || v.size() > 16000000)
            throw runtime_error("incomplete traversal");
        if (depth % 500 == 0)
            cerr << depth << ' ' << v.size() << ' ' << work << ' ' << elapsed() << endl;
#pragma omp parallel for schedule(dynamic, 1024)
        for (int i = 0; i < int(v.size()); i++) {
            int id = omp_get_thread_num();
            auto &job = workers[id];
            auto old = job.out.size();
            job.expand(v[i]);
            if (job.out.size() > old && status[id].taken(v[i]))
                job.out.resize(old);
        }
        work += v.size();
        v.clear();
        for (auto &j : workers) {
            v.insert(v.end(), j.out.begin(), j.out.end());
            j.out.clear();
        }
    }
    set<Word> duplicates;
    for (auto &x : status)
        duplicates.insert(x.checking.begin(), x.checking.end());
    // The cache is scheduling-dependent. Every class actually suppressed
    // in this run must fail the raw test, regardless of cache placement.
    const int limit = strips::bound(K);
    vector<Solve<K>> raw(limit + 1);
    vector<Word> path;
    set<string> neutral;
    auto check = [&](auto &&self, int left, Word now, Word target) -> void {
        if (!path.empty() && now == target)
            strips::test(bits, K, path, neutral);
        if (!left)
            return;
        path.push_back(now);
        auto &q = raw[left];
        q.out.clear();
        q.expand(now);
        for (Word nxt : q.out)
            self(self, left - 1, nxt, target);
        path.pop_back();
    };
    for (Word v : duplicates)
        check(check, limit, v, v);
    if (!neutral.empty())
        throw logic_error("unexpected neutral cut");
    cerr << "completed " << work << " expanded, " << duplicates.size()
         << " repeated classes tested, " << elapsed() << " s\n";
    cout << bits << " " << starts << " " << limit << " 0\n";
}
} // namespace
int main(int argc, char **argv) try {
    Rules r(10);
    setup(r);
    switch (argc == 2 ? std::stoi(argv[1]) : 0) {
    case 8:
        prove<4>(r);
        break;
    case 16:
        prove<8>(r);
        break;
    case 24:
        prove<12>(r);
        break;
    case 32:
        prove<16>(r);
        break;
    default:
        throw std::invalid_argument("period must be 8, 16, 24 or 32");
    }
    return 0;
} catch (const std::exception &e) {
    std::cerr << e.what() << '\n';
    return 1;
}
