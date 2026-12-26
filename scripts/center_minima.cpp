// Sharp return length ten in base 1446. Every short necklace except
// alternating eight has a finite exterior tree. For alternating eight,
// exhaust predecessors of the possible periodic interiors instead.
#include "paired_meet.hpp"
#include <set>
#include <tuple>

namespace {
using namespace std;
using namespace lychrel::returns;
constexpr int base = 1446;
const string alternating = "01010101";

void require(bool ok, const char *message) {
    if (!ok)
        throw logic_error(message);
}

vector<Key> successor(Inward &in, Key k, bool root) {
    auto method = [&](bool audit) {
        vector<Key> row;
        for (auto e : in.edges(k, root, audit))
            row.push_back(e.to);
        sort(row.begin(), row.end());
        // The same edge can be recovered from different neutral columns.
        row.erase(unique(row.begin(), row.end()), row.end());
        return row;
    };
    auto row = method(false);
    require(row == method(true), "inward successor disagreement");
    return row;
}

void tree(const string &bits) {
    Inward in(bits);
    in.radix(base);
    set<Key> seen;
    vector<pair<Key, int>> queue{{0, 0}};
    for (size_t i = 0; i < queue.size(); ++i) {
        auto [k, d] = queue[i];
        for (auto z : successor(in, k, i == 0)) {
            require(seen.insert(z).second, "repeated vertex, not a tree");
            require(seen.size() <= 1000000, "tree size limit");
            queue.emplace_back(z, d + 1);
        }
    }
    cout << "T " << bits << " " << queue.size() << " " << queue.back().second << "\n";
}

// Align an even phase with reflection j -> 3-j modulo four. The input
// opposite sums are (a,D-a,D-a,a), indexed from the low end.
Key four(Inward &in, int a, int D) {
    int q[4] = {a, D - a, D - a, a}, axis = 3;
    Key k = 0;
    for (int t = 0; t < in.p; ++t) {
        if (q[0] == q[1] && q[0] == q[2] && q[0] == q[3])
            return 0; // subsequent words are constant
        int h = 0;
        for (int v : q)
            h = (v + h) / base;
        int c[5] = {h}, y[4];
        for (int i = 0; i < 4; i++) {
            c[i + 1] = (q[i] + c[i]) / base;
            y[i] = (q[i] + c[i]) % base;
        }
        require(c[4] == h, "unsettled carry");
        int j = in.index[t];
        if (j < 0)
            k |= in.plain(t, h, c[axis + 1]);
        else {
            axis = (axis + 1) % 4;
            k |= in.slot(j, q[axis] - base * c[axis + 1] + h, 1 << h);
        }
        for (int i = 0; i < 4; i++)
            q[i] = y[i] + y[(axis + 4 - i) % 4];
    }
    return q[0] == a && q[1] == D - a && q[2] == D - a && q[3] == a ? k : 0;
}

void exclude(Inward &in, const set<Key> &goals, const string &name) {
    Outward out(alternating);
    out.radix(base);
    auto roots = successor(in, 0, true);
    Side q;
    q.clear(in.choices);
    for (auto k : goals)
        q.add(k, none);
    size_t links = 0;
    while (q.pending()) {
        Key k = q.keys[q.head++];
        for (Key u : roots)
            require(!meet(u, k, in.choices), "reachable interior");
        auto a = out.edges(k, false);
        auto b = out.edges(k, true);
        sort(a.begin(), a.end());
        sort(b.begin(), b.end());
        a.erase(unique(a.begin(), a.end()), a.end());
        b.erase(unique(b.begin(), b.end()), b.end());
        require(a == b, "outward predecessor disagreement");
        for (auto v : a) {
            ++links;
            q.add(v, none);
        }
        require(q.keys.size() <= 2000000, "inverse size limit");
    }
    cout << "I " << name << " " << goals.size() << " " << q.head << " " << links << "\n";
}

void inspect() {
    lychrel::outer::Match job(alternating);
    auto &in = job.in;
    in.radix(base);
    set<Key> neutral, flat, periodic;
    constexpr int n = base - 1, m = 255;
    for (int i = 0; i < 256; i++) {
        string c;
        for (int j = 0; j < 8; j++)
            c += char('0' + ((i >> j) & 1));
        neutral.insert(job.tail(c));
    }
    for (int d = 0; d <= n; d++)
        if (m * d % n == 0)
            flat.insert(in.stable(d));
    for (int D = 0; D <= 4 * n; D++) {
        if (m * D % n != 0 || D % gcd(n, m) != 0)
            continue;
        for (int a = max(0, D - 2 * n); a <= min(2 * n, D); a++) {
            if (auto k = four(in, a, D)) {
                periodic.insert(k);
                cout << "Q " << D << " " << a;
                for (int t = 0; t < in.p; t++) {
                    int j = in.index[t];
                    if (j < 0) {
                        int u = (k >> in.shift[t]) & 3;
                        cout << " " << -(u >> 1) << " " << (u & 1);
                    } else {
                        int c = in.bits(k, j) - 1;
                        cout << " " << in.read(k, j) - c << " " << c;
                    }
                }
                cout << "\n";
            }
        }
    }
    exclude(in, periodic, "four");
    exclude(in, flat, "flat");
    exclude(in, neutral, "neutral");
}
} // namespace

int main() try {
    for (int p : {8, 9}) {
        set<string> schedules;
        for (int mask = 1; mask < (1 << p); mask++) {
            if (2 * popcount(unsigned(mask)) > p)
                continue;
            string s;
            for (int j = 0; j < p; ++j)
                s += char('0' + ((mask >> j) & 1));
            string best = s;
            for (int j = 1; j < p; ++j)
                best = min(best, s.substr(j) + s.substr(0, j));
            schedules.insert(best);
        }
        for (auto &bits : schedules)
            if (bits != alternating)
                tree(bits);
    }
    inspect();
    return 0;
} catch (const exception &e) {
    cerr << e.what() << "\n";
    return 1;
}
