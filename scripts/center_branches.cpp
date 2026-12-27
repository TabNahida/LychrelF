// Search longer alternating centers with a bounded cache and an explicit DFS stack.
#include "paired_walk.hpp"
#include <bit>
#include <limits>

namespace {
using namespace std;
using namespace lychrel::alternating;
using Wide = __uint128_t;
struct Solver : Navigator<Wide, 40> {
    vector<Wide> cache;
    vector<Alt> steps;
    bool keep;
    U calls = 0, hits = 0, done = 0;
    Solver(int b, string carry, bool path) : Navigator(b, carry), keep(path) {}

    struct Job {
        Wide x;
        int depth, rank;
    };
    static U hash(Wide x) {
        U h = (U(x >> 40) * 0xbf58476d1ce4e5b9ULL) ^ (U(x) * 0x94d049bb133111ebULL);
        return h ^ (h >> 32);
    }
    // The hash selects slots, but only full keys can match. Eviction
    // and the sampling filter may cause extra visits. We never infer
    // absence from a timeout or from exhausting a resource bound.
    template <bool Full> bool seen(Wide x) {
        U h = hash(x);
        constexpr unsigned shift = Full ? 5 : 8;
        if (h & ((1u << shift) - 1))
            return false;
        Wide &old = cache[(h >> shift) & (cache.size() - 1)];
        if (old == x + 1)
            return true;
        old = x + 1;
        return false;
    }
    // Until we overwrite path[d], its prefix is precisely the stack
    // of ancestors. Check the parent, root and a power-of-two anchor.
    // Reverse the new work so smaller branch numbers are popped first.
    template <bool Full> void solve(U cap, bool flip = false) {
        cache.resize(1u << 24);
        vector<Job> todo{{root(), 0, 0}};
        vector<Wide> path;
        // In full mode, link every ancestor with the same bucket.
        // Backtracking restores the previous bucket head in constant time.
        vector<int> top(Full ? 1u << 15 : 0, -1), previous;
        vector<unsigned> address;
        int furthest = 0;
        while (!todo.empty()) {
            auto [x, d, k] = todo.back();
            todo.pop_back();
            ++calls;
            if constexpr (Full) {
                while (path.size() > size_t(d)) {
                    top[address.back()] = previous.back();
                    path.pop_back();
                    address.pop_back();
                    previous.pop_back();
                }
                if (d > 0 && (x == root() || x == path[d - 1] || seen<true>(x)))
                    continue;
                unsigned slot = hash(x) & (top.size() - 1);
                bool repeated = false;
                for (int i = top[slot]; i != -1; i = previous[i]) {
                    if (path[i] == x) {
                        repeated = true;
                        break;
                    }
                }
                if (repeated)
                    continue;
                previous.push_back(top[slot]);
                address.push_back(slot);
                top[slot] = d;
            } else if (d > 0 && (x == root() || x == path[d - 1] ||
                                 x == path[bit_floor(unsigned(d)) - 1] || seen<false>(x)))
                continue;
            ++hits;
            if (d > 3000000 || hits > cap || todo.size() > 30000000)
                throw runtime_error("incomplete center");
            furthest = max(furthest, d);
            path.resize(d + 1);
            path[d] = x;
            steps.resize(d);
            if (k > numeric_limits<Alt>::max())
                throw length_error("branch rank");
            if (d)
                steps.back() = Alt(k);
            U z = todo.size();
            if (children(x, [&](U l, U r, int j) { todo.push_back({pack(l, r), d + 1, j}); })) {
                cerr << base << " center " << d << " " << hits << " " << calls << endl;
                if (keep)
                    lift(x, steps, flip);
                else
                    cout << base << " " << d << " " << done << " " << hits << " " << calls << endl;
                return;
            }
            ++done;
            if (todo.size() > z + 1)
                reverse(todo.begin() + z, todo.end());
            if (done % 250000000 == 0)
                cerr << base << " " << done << " " << calls << " " << d << " " << furthest << " "
                     << todo.size() << endl;
        }
        cerr << base << " no center " << done << " " << calls << " " << furthest << endl;
        cout << base << " -1 " << done << " " << hits << " " << calls << endl;
    }
};
} // namespace

int main() try {
    char mode;
    int b;
    string c;
    uint64_t limit;
    while (cin >> mode) {
        if (!(cin >> b >> c >> limit) || (mode != 'W' && mode != 'C' && mode != 'B') || b < 3 ||
            b > 100001 || (c != "01" && !(mode == 'B' && c == "10")) || !limit ||
            limit > 500000000000ULL)
            throw invalid_argument("expected W/C/B, base, 01 (or 10 for B), limit");
        Solver s(b, "01010101", mode != 'C');
        if (mode == 'B')
            s.solve<true>(limit, c == "10");
        else
            s.solve<false>(limit);
    }
    if (!cin.eof())
        throw runtime_error("bad job");
    return 0;
} catch (const exception &e) {
    cerr << e.what() << "\n";
    return 1;
}
