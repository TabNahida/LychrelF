// Exact breadth-first search for a shortest closing path.
#include "exact_buckets.hpp"
#include "paired_walk.hpp"
#include <deque>

namespace {
using namespace std;
using namespace lychrel;
using namespace lychrel::alternating;
struct Solver : Navigator<U, 32> {
    ExactBuckets seen;
    bool keep;
    // In breadth-first order record the 1-based rank of each *new*
    // child, then a zero delimiter per processed parent. No parent
    // indices or full old layers are retained.
    deque<Alt> tape;
    U calls = 0, hits = 0, done = 0;
    Solver(int b, string carry, bool path) : Navigator(b, carry), keep(path) {}
    void witness(U target, int depth) {
        // Reading the ranks backwards decrements the child id.
        // Each delimiter decrements the parent id.
        U need = done, parent = done, total = hits;
        vector<Alt> steps;
        for (auto i = tape.rbegin(); i != tape.rend() && need > 0; ++i) {
            if (*i == 0) {
                --parent;
                continue;
            }
            if (--total == need) {
                steps.push_back(*i);
                need = parent;
            }
        }
        if (need || int(steps.size()) != depth)
            throw logic_error("missing parent");
        reverse(steps.begin(), steps.end());
        lift(target, steps);
    }
    void solve(U cap) {
        vector<U> bin, next;
        auto add = [&](U x, int rank) {
            ++calls;
            if (seen.put(x)) {
                if (rank > 65535)
                    throw logic_error("index");
                if (keep && rank)
                    tape.push_back(Alt(rank));
                next.push_back(x);
                ++hits;
            }
        };
        add(root(), 0);
        for (int i = 0; next.size(); i++) {
            bin.swap(next);
            next.clear();
            if (hits > cap)
                throw runtime_error("incomplete center");
            for (U x : bin) {
                bool closed = children(x, [&](U l, U r, int j) { add(pack(l, r), j); });
                if (closed) {
                    if (keep)
                        witness(x, i);
                    else
                        cout << base << " " << i << " " << done << " " << hits << " " << calls
                             << endl;
                    return;
                }
                if (keep)
                    tape.push_back(0);
                ++done;
            }
        }
        if (keep)
            throw runtime_error("no center");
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
        if (!(cin >> b >> c >> limit) || (mode != 'W' && mode != 'C') || b < 3 || b > 8191 ||
            c.size() != 2 || c.find_first_not_of("01") != string::npos || !limit ||
            limit > 4000000000ULL)
            throw invalid_argument("expected W or C, base, two carries, limit");
        Solver s(b, c + c + c + c, mode == 'W');
        s.solve(limit);
    }
    if (!cin.eof())
        throw runtime_error("bad job");
    return 0;
} catch (const exception &e) {
    cerr << e.what() << "\n";
    return 1;
}
