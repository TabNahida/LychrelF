// Arbitrary-width neutral returns. Print one exact path when requested.
// A resource stop is never interpreted as nonexistence.
#include "paired_join.hpp"
#include "paired_meet.hpp"
#include "product_four.hpp"

namespace {
using namespace lychrel::returns;
using lychrel::joins::Center;
using lychrel::outer::Match;
using namespace std;

constexpr Id exterior_limit = 35000000;
// Fail closed if the two exterior frontiers cannot be completed.
// This is a work ceiling, not a bound on the length of a return.
constexpr Id fourLimit(int b) { return b > 250001 ? 460000000 : 140000000; }
constexpr Id single_limit = 20000000;
constexpr Id fourCenterLimit(int b) { return b > 500001 ? 180000000 : single_limit; }

string flip(string c) {
    for (auto &x : c)
        x ^= 1;
    return c;
}

// The exterior root need not be invariant under complement. Only
// the center is complemented, so try all four actual exterior targets.
vector<string> targets(string c) {
    string r = c.substr(2) + c.substr(0, 2);
    return {c, r, flip(c), flip(r)};
}

struct Totals {
    long long jobs = 0, outer = 0, inner = 0, neutral = 0, matches = 0;
    void report(int p, int lo, int hi) const {
        cout << "T " << p << " " << lo << " " << hi << " " << jobs << " " << outer << " " << inner
             << " " << neutral << " " << matches << endl;
    }
};

int radius(Center &s, Id limit, Totals &stats) {
    if (s.n != 1)
        throw logic_error("expected one group");
    lychrel::joins::Single bfs;
    auto &g = s.cols[0];
    int answer = bfs.run(g, g.nodes[s.initial[0]].x, limit);
    stats.inner += bfs.state.size();
    if (answer < 0)
        return answer;
    int r = 0;
    for (Id j = answer; bfs.parent[j] != bfs.missing; j = bfs.parent[j])
        ++r;
    return r;
}

void four(int lo, int hi) {
    Totals t;
    Match ex("0101");
    for (int b = lo; b <= hi; ++b)
        for (int u = 0; u < 8; ++u) {
            // Time starts three steps before L. The bit at L can be
            // fixed to zero by complementing the central gap.
            string c = "0000";
            for (int j = 0; j < 3; ++j)
                c[j] += u >> j & 1;
            ++t.jobs;
            Center s(b, "0101", c, 0);
            int r = radius(s, 5000, t);
            if (r == -1)
                continue;
            ++t.neutral;
            char hit = ex.run(b, targets(c), 900000, false);
            t.outer += ex.left.head + ex.right.head;
            if (hit != 'H' && hit != '?')
                continue;
            if (r == -2)
                r = radius(s, single_limit, t);
            if (r == -1)
                continue;
            if (hit == '?') {
                if (b > 500001) {
                    // First check reachability without materializing a large parent tree.
                    std::vector<Key> goals;
                    for (const auto &v : targets(c))
                        goals.push_back(ex.tail(v));
                    ProductFour sparse;
                    int w = sparse.run(b, goals, 2000000000);
                    t.outer += sparse.visits;
                    if (w == -1)
                        continue;
                    if (w < 0)
                        throw runtime_error("product limit at " + to_string(b) + " " + c);
                    hit = ex.run(b, targets(c), fourLimit(b), false);
                    t.outer += ex.left.head + ex.right.head;
                    if (hit != 'H' || int(ex.digits.size()) != w)
                        throw runtime_error("product path at " + to_string(b) + " " + c);
                } else {
                    hit = ex.run(b, targets(c), fourLimit(b), false);
                    t.outer += ex.left.head + ex.right.head;
                }
                if (hit == '?')
                    throw runtime_error("exterior limit at " + to_string(b) + " " + c);
            }
            if (hit != 'H')
                continue;
            if (r == -2 && b > 500001)
                r = radius(s, fourCenterLimit(b), t);
            if (r == -2)
                throw runtime_error("center limit at " + to_string(b));
            if (r < 0)
                continue;
            int odd = ex.root != c && ex.root != flip(c);
            ++t.matches;
            cout << "H " << b << " 0101 " << ex.root << " " << odd << " " << ex.digits.size() << " "
                 << r << endl;
        }
    t.report(4, lo, hi);
}

string carries(const Inward &s, Key k) {
    string c;
    for (int i = 0; i < s.p; i++) {
        int j = s.index[i];
        if (j < 0) {
            int a = (k >> s.shift[i]) & 3;
            if (a != 1 && a != 2)
                return {};
            c += char('0' + (a & 1));
        } else {
            int bit = s.bits(k, j) == 2;
            if (s.read(k, j) != (s.b + 1) * bit - 1)
                return {};
            c += char('0' + bit);
        }
    }
    return c;
}

void other(int p, int lo, int hi) {
    Totals t;
    Side q;
    // Exactly two overflows. The shorter of their two gaps has
    // 0,...,floor((p-2)/2) ordinary steps.
    for (int gap = 0; gap <= (p - 2) / 2; gap++) {
        string bits = string(p - 2 - gap, '0') + "1" + string(gap, '0') + "1";
        Inward in(bits);
        Match reverse(bits);
        for (int b = lo; b <= hi; ++b) {
            t.jobs++;
            in.radix(b);
            q.clear(0);
            for (auto e : in.edges(0, true, false))
                q.add(e.to, none);
            int depth = 1;
            size_t stop = q.keys.size();
            map<string, int> reached;
            Id i = 0;
            for (; i < q.keys.size() && i < 30000; i++) {
                if (i == stop) {
                    stop = q.keys.size();
                    ++depth;
                }
                Key k = q.keys[i];
                auto c = carries(in, k);
                if (!c.empty())
                    reached.emplace(c, depth);
                for (auto &e : in.edges(k, false, false))
                    q.add(e.to, i);
            }
            t.outer += i;
            // Large exterior components are rare. Test every remaining
            // target separately by a complete two-ended search.
            if (i < q.keys.size()) {
                for (int u = 0; u < (1 << p); u++) {
                    string c(p, '0');
                    for (int j = 0; j < p; j++)
                        c[j] += u >> j & 1;
                    if (reached.count(c))
                        continue;
                    char hit = reverse.run(b, {c}, p == 5 ? 120000000 : exterior_limit, false);
                    t.outer += reverse.left.head + reverse.right.head;
                    if (hit == '?')
                        throw runtime_error("exterior limit at " + to_string(b) + " " + c);
                    if (hit == 'H')
                        reached[c] = reverse.digits.size();
                }
            }
            for (auto &[c, w] : reached) {
                ++t.neutral;
                cout << "N " << b << " " << bits << " " << c << " " << w << endl;
                for (int odd : {0, 1}) {
                    Center s(b, bits, c, odd);
                    int r = radius(s, single_limit, t);
                    if (r == -2)
                        throw runtime_error("center limit at " + to_string(b));
                    if (r >= 0) {
                        ++t.matches;
                        cout << "H " << b << " " << bits << " " << c << " " << odd << " " << w
                             << " " << r << endl;
                    }
                }
            }
        }
    }
    t.report(p, lo, hi);
}

void witness(int b, const string &bits, const string &c, int odd) {
    Center s(b, bits, c, odd);
    int goal = s.solve(s.n == 1 ? (bits == "0101" ? fourCenterLimit(b) : single_limit) : 2000000);
    if (goal < 0)
        throw runtime_error("missing center at " + to_string(b));
    Match ex(bits);
    if (ex.run(b, {c}, bits == "0101" ? fourLimit(b) : exterior_limit, false) != 'H')
        throw runtime_error("missing exterior at " + to_string(b));
    auto path = s.path(goal);
    cout << b << " " << bits << " " << c << " " << ex.digits.size() << " " << odd << " "
         << path.size() - 1 << "\nO";
    for (auto [y, x] : ex.digits)
        cout << " " << y << " " << x;
    cout << "\nP";
    for (auto x : path)
        for (auto cut : s.emit(x))
            cout << " " << cut.a << " " << cut.d;
    cout << endl;
}
} // namespace

int main() try {
    char op;
    while (cin >> op) {
        if (op == 'W') {
            int b, odd;
            string bits, c;
            if (!(cin >> b >> bits >> c >> odd))
                throw invalid_argument("witness request");
            witness(b, bits, c, odd);
        } else if (op == 'S') {
            int p, lo, hi;
            if (!(cin >> p >> lo >> hi) || lo < 5 || hi < lo || p < 4 || p > 11 ||
                hi > (p == 5   ? 2000000
                      : p == 4 ? 1000001
                               : 100001))
                throw invalid_argument("survey bounds");
            if (p == 4) {
                if (lo < 17)
                    throw invalid_argument("use the small-base census");
                four(lo, hi);
            } else
                other(p, lo, hi);
        } else
            throw invalid_argument("request");
    }
    return 0;
} catch (exception &e) {
    cerr << e.what() << endl;
    return 1;
}
