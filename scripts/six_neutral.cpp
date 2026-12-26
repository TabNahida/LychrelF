// Six additions with two complementary growing digits. At growth three
// also allow a finite separator followed by a third, central, constant run.
#include "paired_join.hpp"
#include "paired_meet.hpp"
#include <bitset>
#include <numeric>

namespace {
using namespace std;
using namespace lychrel::returns;
using lychrel::joins::Center;
using lychrel::joins::Gate;
using lychrel::joins::Group;
using lychrel::joins::Single;
using lychrel::joins::U;
using lychrel::outer::Match;

struct Counts {
    I tested = 0, closed = 0, touched = 0, centers = 0, inner = 0, meets = 0, outer = 0, hits = 0;
    void report(const string &bits, int lo, int hi) const {
        cout << "R " << bits << ' ' << lo << ' ' << hi << ' ' << tested << ' ' << closed << ' '
             << touched << ' ' << centers << ' ' << inner << ' ' << meets << ' ' << outer << ' '
             << hits << endl;
    }
};

string flip(string s) {
    for (char &bit : s)
        bit ^= 1;
    return s;
}

// A temporal carry and its complement require isomorphic inner searches.
// The exterior starts at an actual root. Both orientations must be tried.
int vector_at(const Inward &in, Key k) {
    int code = 0;
    for (int i = 0; i < 6; i++) {
        int j = in.index[i], c;
        if (j < 0) {
            int z = (k >> in.shift[i]) & 3;
            if (z != 1 && z != 2)
                return -1;
            c = z & 1;
        } else {
            c = in.bits(k, j) == 2;
            if (in.read(k, j) != (in.b + 1) * c - 1)
                return -1;
        }
        code = 2 * code + c;
    }
    return code;
}

constexpr Id full_limit = 10000000;

void paired(const string &bits, int lo, int hi, bool audit) {
    Inward in(bits);
    Match join(bits);
    Side q;
    Counts t;
    for (int b = lo; b <= hi; b++) {
        ++t.tested;
        in.radix(b);
        q.clear(0);
        for (auto e : in.edges(0, true, audit))
            q.add(e.to, none);
        bitset<64> seen;
        while (q.pending() && q.head < 1900) {
            Key k = q.keys[q.head++];
            int code = vector_at(in, k);
            if (code >= 0)
                seen.set(code);
            for (auto e : in.edges(k, false, audit))
                q.add(e.to, none);
        }
        t.touched += q.head;
        t.closed += !q.pending();
        for (int x = 0; x < 32; x++) {
            bool reached = seen[x] || seen[63 - x];
            if (!q.pending() && !reached)
                continue;
            string c = bitset<6>(seen[x] ? x : seen[63 - x] ? 63 - x : x).to_string();
            for (int odd = 0; odd < 2; odd++) {
                ++t.centers;
                Center center(b, bits, c, odd);
                Single bfs;
                auto &g = center.cols[0];
                U start = g.nodes[center.initial[0]].x;
                auto radius = [&](Id limit) {
                    int r = bfs.run(g, start, limit);
                    t.inner += bfs.state.size();
                    return r;
                };
                int r = radius(reached ? full_limit : 2000);
                if (r == -1)
                    continue;
                if (!reached) {
                    t.meets++;
                    char state = join.run(b, {c, flip(c)}, full_limit, audit);
                    t.outer += join.left.head + join.right.head;
                    if (state == '?') {
                        if (r == -2 && radius(full_limit) == -1)
                            continue;
                        throw runtime_error("incomplete exterior at " + to_string(b) + " " + bits +
                                            " " + c);
                    }
                    if (state != 'H')
                        break;
                    c = join.root;
                    reached = true;
                }
                if (r == -2)
                    r = radius(full_limit);
                if (r == -2)
                    throw runtime_error("incomplete center at " + to_string(b));
                if (r >= 0) {
                    int d = 0;
                    for (Id v = r; bfs.parent[v] != none; v = bfs.parent[v])
                        ++d;
                    ++t.hits;
                    cout << "H " << b << " " << bits << " " << c << " " << odd << " " << d << '\n';
                }
            }
        }
    }
    t.report(bits, lo, hi);
}

// Shift the low side once, at the last overflow. The two other overflows
// shift the high side. The six labels below start at the low shift.
int seam(const Group &g, int x, const set<U> &targets, Counts &t) {
    U root = 0;
    for (int i = 0; i < 6; i++)
        root |= U(g.gate[i].neutral((x >> (5 - i)) & 1)) << g.pos[i];
    Single q;
    q.add(root, none);
    ++t.centers;
    for (Id i = 0; i < q.state.size(); ++i) {
        if (q.state.size() > 3000000)
            return -2;
        ++t.inner;
        auto v = g.inspect(q.state[i]);
        if (targets.contains(v.x))
            return 1;
        auto add = [&](U y) { q.add(y, i); };
        // Only the L demand and the column equations are needed here.
        // No finite-gap acceptance test is used on this two-H group.
        g.undo(add, v, 5, v.demand, 0);
    }
    return -1;
}

void interfaces(int lo, int hi, bool audit) {
    Counts t;
    Match join("010101");
    for (int b = lo; b <= hi; b++) {
        int n = b - 1, r = gcd(n, 63), denom = gcd(r, n / r);
        if (denom == 1)
            continue;
        ++t.tested;
        Group g(b,
                {{Gate::L, b}, {Gate::O, b}, {Gate::H, b}, {Gate::O, b}, {Gate::H, b}, {Gate::O, b}});
        set<U> targets;
        for (int j = 1; j < denom; j++) {
            int d = n / denom * j;
            U label = 0;
            for (int i = 0; i < 6; i++) {
                int e = 2 * d >= b;
                d = 2 * d - n * e;
                const auto &col = g.gate[i];
                int a = (col.mode == Gate::H ? d : 0) - e, beta = e - (col.mode == Gate::L ? d : 0);
                label |= U(col.code(a, beta)) << g.pos[i];
            }
            targets.insert(label);
        }
        for (int x = 0; x < 32; x++) {
            int status = seam(g, x, targets, t);
            if (status == -1) {
                ++t.closed;
                continue;
            }
            // Convert L O H O H O back to O H O H O H.
            string c = bitset<6>(x).to_string();
            rotate(c.begin(), c.begin() + 1, c.end());
            ++t.meets;
            char state = join.run(b, {c, flip(c)}, full_limit, audit);
            t.outer += join.left.head + join.right.head;
            if (state == '?' || state == 'H')
                throw runtime_error("unexcluded interface at " + to_string(b) + " " + c);
        }
    }
    t.report("010101", lo, hi);
}
} // namespace

int main() try {
    string kind;
    int lo, hi;
    while (cin >> kind >> lo >> hi) {
        if ((kind != "packed" && kind != "interval") || lo < 3 || lo > hi || hi > 100001)
            throw invalid_argument("expected interval|packed and bounds in 3..100001");
        for (string bits : {"000011", "000101", "001001"})
            paired(bits, lo, hi, kind == "packed");
        interfaces(lo, hi, kind == "packed");
    }
    if (!cin.eof())
        throw invalid_argument("input");
} catch (const exception &e) {
    cerr << e.what() << '\n';
    return 1;
}
