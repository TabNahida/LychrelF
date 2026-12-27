// Alternating eight-step returns with two equal temporal groups.
// Interchange the groups during search and lift the path on output.
#include "exact_buckets.hpp"
#include "paired_join.hpp"
#include "paired_meet.hpp"
#include <cstdint>
#include <deque>

namespace {
using namespace std;
using namespace lychrel::joins;
U pack(U a, U b) {
    if (a > b)
        swap(a, b);
    if (b >> 32)
        throw length_error("center width");
    return a + b * (U(1) << 32);
}
using namespace lychrel;
using Alt = uint16_t;
struct Solver {
    int base;
    string c;
    Center center;
    Group &g;
    ExactBuckets seen;
    bool keep;
    // In breadth-first order record the 1-based rank of each *new*
    // child, then a zero delimiter per processed parent. No parent
    // indices or full old layers are retained.
    deque<Alt> tape;
    U calls = 0, hits = 0, done = 0;
    Solver(int b, string carry, bool path)
        : base(b), c(carry), center(b, "01010101", c, 0), g(center.cols[0]), keep(path) {
        if (g.nodes[0].x != center.cols[1].nodes[0].x)
            throw logic_error("initial groups");
    }
    U root() { return pack(g.nodes[0].x, center.cols[1].nodes[0].x); }
    template <class F> bool children(U x, F callback) {
        auto k = g.inspect(Id(x)), y = g.inspect(x >> 32);
        if (k.final == y.demand && y.final == k.demand)
            return true;
        U values[128];
        int n = 0;
        auto emit = [&](U u) {
            if (n == 128)
                throw logic_error("too many options");
            values[n++] = u;
        };
        g.undo(emit, k, 3, y.demand, 0);
        if (n) {
            int index = 0;
            auto join = [&](U v) {
                for (int j = 0; j < n; j++)
                    callback(values[j], v, ++index);
            };
            g.undo(join, y, 3, k.demand, 0);
        }
        return false;
    }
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
        outer::Match outside("01");
        if (outside.run(base, {c.substr(0, 2)}, 1000000, false) != 'H')
            throw runtime_error("no exterior");
        cout << base << " 01010101 " << c << " " << outside.digits.size() << " 0 " << depth
             << "\nO";
        for (auto [a, d] : outside.digits)
            cout << " " << a << " " << d;
        cout << "\nP";
        bool sw = false;
        auto emit = [&](U x) {
            Cut cuts[8]{};
            for (int j = 0; j < 2; j++) {
                U s = Id(x >> (32 * (int(sw) ^ j)));
                for (int i = 0; i < 4; i++)
                    cuts[(center.shift + 4 * j + i) % 8] = g.at(s, i);
            }
            for (auto v : cuts)
                cout << " " << v.a << " " << v.d;
        };
        U x = root();
        emit(x);
        for (auto rank : steps) {
            bool found = false;
            U next = 0;
            children(x, [&](U l, U r, int j) {
                if (rank == j) {
                    next = pack(l, r);
                    sw ^= l > r;
                    found = true;
                }
            });
            if (!found)
                throw logic_error("bad rank");
            x = next;
            emit(x);
        }
        if (x != target)
            throw logic_error("target mismatch");
        cout << endl;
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
