// An independent blocked traversal for a raw radial circuit in the full range.
// Invert the temporal segments starting at a boundary of small support.
// No forward tables or solver code from decimal_ring.
#define main independent_frontiers
#include "audit_one_run_frontiers.cpp"
#undef main
#include "audit_decimal_strips.hpp"
#include <atomic>
#include <chrono>
#include <mutex>
#include <unordered_set>
#ifndef _OPENMP
int omp_get_thread_num() { return 0; }
#endif

namespace {
using namespace std;
constexpr unsigned all = (1u << 19) - 1;
struct Index {
    const Segment *col;
    unsigned first;
    unsigned advance[3][128]{};
    void init(const Segment &s) {
        col = &s;
        first = s.pull(all);
        for (int j = 0; j < 3; j++)
            for (int i = 1; i < 128; i++) {
                int q = 7 * j + countr_zero(unsigned(i));
                advance[j][i] = advance[j][i & (i - 1)] | (q < 19 ? s.image[q] : 0);
            }
    }
    unsigned image(unsigned v) const {
        return advance[0][v & 127] | advance[1][(v >> 7) & 127] | advance[2][v >> 14];
    }
};
struct HashKey {
    size_t operator()(Key v) const {
        Mask h = Mask(v ^ (v >> 59)) * 0x94d049bb133111ebULL;
        return (h ^ (h >> 29)) * 0xbf58476d1ce4e5b9ULL;
    }
};
template <int G> struct Branches {
    Index index[128];
    const Index *item[G];
    unsigned allow[G + 1];
    int pos[G];
    vector<Key> next;
    Branches() {
        for (int i = 0; i < 128; i++)
            index[i].init(segments[2][i]);
    }
    void back(int j, int last, Key state, unsigned possible) {
        if (j < 0) {
            next.push_back(state);
            return;
        }
        for (Link link : item[j]->col->incoming[last]) {
            if (!(allow[j] >> link.before & 1))
                continue;
            unsigned v = segments[2][link.output].pull(possible);
            if (v)
                back(j - 1, link.before, state | (Key(link.output) << pos[j]), v);
        }
    }
    void operator()(Key state) {
        next.clear();
        int id[G];
        for (int i = 0; i < G; i++)
            id[i] = (state >> (7 * i)) & 127;
        unsigned good = all;
        int at = 0;
        // At a boundary the previous segment must end and
        // the next must start at the same sum.
        for (int i = 0; i < G; i++) {
            unsigned v = index[id[(i + G - 1) % G]].col->last & index[id[i]].first;
            if (!v)
                return;
            if (popcount(v) < popcount(good))
                good = v, at = i;
        }
        for (int i = 0; i < G; i++) {
            int j = (at + i) % G;
            pos[i] = 7 * j;
            item[i] = &index[id[j]];
        }
        for (unsigned v = good; v; v &= v - 1) {
            int q = countr_zero(v);
            unsigned w = allow[0] = 1u << q;
            for (int i = 0; i < G && w; i++)
                w = allow[i + 1] = item[i]->image(w);
            if (w >> q & 1)
                back(G - 1, q, 0, all);
        }
    }
};

template <int G> void search() {
    period = 2 * G;
    growth = G;
    Roots roots;
    roots.find();
    if (roots.groups.size() != 1)
        throw logic_error("wrong schedule count");
    auto &[bits, first] = *roots.groups.begin();
    string pattern;
    for (int i = 0; i < G; i++)
        pattern += "01";
    for (int i = 0; i < period; i++)
        if (int(bits >> i & 1) != pattern[i] - '0')
            throw logic_error("unexpected growth");
    Schedule norm(bits);
    // Rotations preserve the graph. Deliberately do not quotient
    // by digit complement in this audit.
    int width = check_strips::limit(G);

    auto start = chrono::steady_clock::now();
    // Explore a short stack per job, then redistribute all leaves.
    // A cached cut has already supplied all children to another job
    // or to this one. Always test a suppressed class for raw circuits.
    struct Bucket {
        mutex lock;
        Key keys[256]{};
    };
    vector<Bucket> cache(1 << 15);
    auto seen = [&](Key x) {
        size_t h = HashKey{}(x);
        h ^= h >> 33;
        auto &page = cache[h & (cache.size() - 1)];
        lock_guard guard(page.lock);
        Key &slot = page.keys[(h >> 15) & 255];
        bool repeated = slot == x + 1;
        slot = x + 1;
        return repeated;
    };
    constexpr int span = 24;
    struct Job {
        Branches<G> levels[span];
        vector<Key> leaves;
        unordered_set<Key, HashKey> repeats;
        Mask count = 0;
    };
    int threads = omp_get_max_threads();
    vector<Job> work(threads);
    vector<Key> frontier = first;
    Mask total = 0;
    for (int depth = 1; !frontier.empty(); depth += span) {
        if (depth > 100000 || frontier.size() > 32000000)
            throw runtime_error("traversal limit");
        if (depth % 480 == 1)
            cerr << depth << ' ' << frontier.size() << ' ' << total << ' '
                 << chrono::duration<double>(chrono::steady_clock::now() - start).count() << endl;
#pragma omp parallel
        {
            auto &job = work[omp_get_thread_num()];
            auto dfs = [&](auto &&self, Key v, int left) -> void {
                if (!left) {
                    job.leaves.push_back(v);
                    return;
                }
                ++job.count;
                auto &next = job.levels[left - 1];
                next(v);
                if (next.next.empty())
                    return;
                Key id = norm.normalize(v);
                if (seen(id)) {
                    job.repeats.insert(id);
                    return;
                }
                for (Key child : next.next)
                    self(self, child, left - 1);
            };
#pragma omp for schedule(dynamic, 64)
            for (size_t i = 0; i < frontier.size(); i++)
                dfs(dfs, frontier[i], span);
        }
        frontier.clear();
        for (auto &j : work) {
            total += j.count;
            j.count = 0;
            frontier.insert(frontier.end(), j.leaves.begin(), j.leaves.end());
            j.leaves.clear();
        }
    }
    vector<Key> tests;
    for (auto &j : work)
        tests.insert(tests.end(), j.repeats.begin(), j.repeats.end());
    sort(tests.begin(), tests.end());
    tests.erase(unique(tests.begin(), tests.end()), tests.end());
    cerr << "checking " << tests.size() << " classes after " << total << " visits" << endl;
    // Recompute each class in the unquotiented graph. No cache, and
    // a distinct output buffer for each remaining radius.
    atomic<bool> bad{false};
#pragma omp parallel
    {
        vector<Branches<G>> raw(width);
        vector<Key> path;
        set<string> found;
        auto check = [&](auto &&self, int left, Key start, Key v) -> void {
            if (!path.empty() && start == v)
                check_strips::accept(pattern, G, path, found);
            if (!left)
                return;
            path.push_back(v);
            auto &row = raw[left - 1];
            row(v);
            for (Key n : row.next)
                self(self, left - 1, start, n);
            path.pop_back();
        };
#pragma omp for schedule(dynamic, 32)
        for (size_t i = 0; i < tests.size(); i++) {
            if (bad.load())
                continue;
            try {
                check(check, width, tests[i], tests[i]);
                if (!found.empty())
                    bad.store(true);
            } catch (const exception &e) {
                cerr << e.what() << endl;
                bad.store(true);
            }
        }
    }
    if (bad.load())
        throw logic_error("failed radial audit");
    cerr << "completed " << total << " " << tests.size() << " "
         << chrono::duration<double>(chrono::steady_clock::now() - start).count() << endl;
    cout << pattern << " " << first.size() << " " << width << " 0\n";
}
} // namespace
int main(int argc, char **argv) try {
    prepare(10);
    switch (argc == 2 ? std::stoi(argv[1]) : 0) {
    case 8:
        search<4>();
        break;
    case 16:
        search<8>();
        break;
    case 24:
        search<12>();
        break;
    case 32:
        search<16>();
        break;
    default:
        throw std::invalid_argument("expected period 8, 16, 24 or 32");
    }
    return 0;
} catch (const std::exception &e) {
    std::cerr << e.what() << '\n';
    return 1;
}
