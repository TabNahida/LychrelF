// Cross-check short neutral returns with an inverse exterior graph
// for 0101, common-bit packing for odd periods, and independent
// center solvers. No grouped center or product of inverse cuts.
#include "return_cuts.hpp"
#include "four_orbit.hpp"
#include <map>
#include <set>
namespace {
namespace col = lychrel::returns;
using namespace std;
using U = uint64_t;
using Id = uint32_t;
struct Four {
    struct Row {
        int a, d, i, f, u, v, j, z;
        // Signed low offset and deferred high digit, up to base 1,000,001.
        static constexpr int width = 21, bias = (1 << 20) - 1;
        static constexpr U mask = (U(1) << width) - 1;
        U key() const {
            return U(d + bias) | (U(u + 1) << width) |
                   (U(-a - 2 * i + 4 * f + 8 * v - 16 * j + 32 * z) << (2 * width));
        }
        explicit Row(U k) {
            d = int(k & mask) - bias;
            u = int((k >> width) & mask) - 1;
            k >>= 2 * width;
            a = -int(k & 1);
            i = -int(k >> 1 & 1);
            f = k >> 2 & 1;
            v = k >> 3 & 1;
            j = -int(k >> 4 & 1);
            z = k >> 5 & 1;
        }
        Row(int a, int d, int i, int f, int u, int v, int j, int z)
            : a(a), d(d), i(i), f(f), u(u), v(v), j(j), z(z) {}
    };
    int b;
    vector<U> seen, queue;
    static size_t hash(U k) {
        k = (k ^ (k >> 20)) * 0xd6e8feb86659fd93ULL;
        return (k ^ (k >> 36));
    }
    void insert(U key) {
        size_t i = hash(key) & (seen.size() - 1);
        while (seen[i]) {
            if (seen[i] == key + 1)
                return;
            i = (i + 1) & (seen.size() - 1);
        }
        seen[i] = key + 1;
        queue.push_back(key);
    }
    void add(U k) {
        if (queue.size() * 3 > 2 * seen.size()) {
            vector<U> prev;
            queue.swap(prev);
            seen.assign(2 * seen.size(), 0);
            for (auto y : prev)
                insert(y);
        }
        insert(k);
    }
    bool step(U key) {
        auto [a, d, i, f, u, v, j, z] = Row(key);
        int q = d == 1 || d == 1 - b ? b - 1 : -a * b - d;
        int s = u + v, r = 2 * s + j * b + z;
        if (q % 2 == 0 && q + a * b + d == 0 && i + f == 0 && s >= 0 && s < b && 2 * r == q)
            return true;
        for (int e = 0; e < 128; e++) {
            int f0 = e & 1, f1 = e >> 1 & 1, c1 = e >> 2 & 1, f2 = e >> 3 & 1, c2 = e >> 4 & 1,
                f3 = e >> 5 & 1, c3 = e >> 6;
            int y0 = q + b * a + f0, y2 = u + f2;
            if (y0 < 0 || y0 >= b || y2 < 0 || y2 >= b)
                continue;
            int t1 = b * (i - c1) + f + f1, t2 = y2 + v - b * c2, t3 = b * (j - c3) + z + f3;
            int x = q - 4 * y0 - 2 * (t1 + t2) - t3;
            if (x < 0 || x >= 4 * b || x % 4)
                continue;
            x /= 4;
            int q1 = x + y0, q2 = 2 * q1 + t1, q3 = q2 + t2;
            int y1 = q1 + b * i + f1, y3 = q3 + b * j + f3;
            auto digit = [&](int a) { return 0 <= a && a < b; };
            if (!digit(y1) || !digit(q2 - y1) || !digit(q3 - y2) || !digit(y3) || !digit(q - y3))
                continue;
            if (q2 - b * f2 < -1 || q2 - b * f2 >= b)
                continue;
            add(Row(-f0, (q + d) / b - x, -f1, c1, q2 - b * f2, c2, -f3, c3).key());
        }
        return false;
    }
    int run(int base, string c, size_t limit) {
        b = base;
        queue.clear();
        seen.assign(64, 0);
        auto v = [&](int i) { return c[i] - '0'; };
        add(Row(v(3) - 1, 1 - b * (1 - v(3)), v(0) - 1, v(0), b * v(1) - 1, v(1), v(2) - 1, v(2))
                .key());
        int depth = 0;
        for (Id k = 0; k < queue.size(); depth++) {
            Id end = queue.size();
            if (end > limit)
                return -2;
            for (; k < end; k++)
                if (step(queue[k]))
                    return depth;
        }
        return -1;
    }
};
// Reverse from all actual exterior orientations of this center class.
// Bits in an ordinary slot are c and 1-c. The overflow cut stores
// C and Z separately, with Z=b*C-1 here.
int distance(OrbitFour &s, int base, string c, size_t limit) {
    s.b = base;
    vector<Key> targets;
    for (int r : {0, 2})
        for (int f : {0, 1}) {
            auto t = [&](int i) { return (c[(i + r) % 4] - '0') ^ f; };
            auto turn = [&](int i) {
                return s.pack(t(i), 1 - t(i), t(i + 1), base * t(i + 1) - 1);
            };
            targets.push_back(turn(0) | (turn(2) << 24));
        }
    return s.solve(base, targets, limit);
}

struct Totals {
    long long jobs = 0, outer = 0, inner = 0, active = 0, hits = 0;
    void report(int p, int lo, int hi) {
        cout << "T " << p << " " << lo << " " << hi << " " << jobs << " " << outer << " " << inner
             << " " << active << " " << hits << endl;
    }
};

void four(int lo, int hi) {
    Four s;
    OrbitFour ex;
    Totals t;
    for (int b = lo; b <= hi; b++)
        for (int a = 0; a < 8; a++) {
            string c = "0000";
            for (int i = 0; i < 3; i++)
                c[i] += a >> i & 1;
            t.jobs++;
            int r = s.run(b, c, 250000);
            t.inner += s.queue.size();
            if (r == -1)
                continue;
            t.active++;
            int w = distance(ex, b, c, 1000000);
            t.outer += ex.work;
            if (w == -1)
                continue;
            if (r == -2) {
                r = s.run(b, c, 30000000);
                t.inner += s.queue.size();
                if (r == -1)
                    continue;
            }
            if (w == -2) {
                w = distance(ex, b, c,
                             b > 500001   ? 2000000000
                             : b > 250001 ? 700000000
                                          : 140000000);
                t.outer += ex.work;
            }
            if (w == -1)
                continue;
            if (b > 500001 && w >= 0 && r == -2) {
                r = s.run(b, c, 180000000);
                t.inner += s.queue.size();
                if (r == -1)
                    continue;
            }
            if (w < 0 || r < 0)
                throw runtime_error("resource limit in base " + to_string(b) + " " + c);
            cout << "H " << b << " 0101 " << c << " 0 " << w << " " << r << endl;
            ++t.hits;
        }
    t.report(4, lo, hi);
}
// Odd periods. Guess the first low digit explicitly, then emit
// successive digits forwards. There is no inverse sum search here.
struct Small {
    using Label = array<pair<int, int>, 7>;
    int b, p, h;
    vector<Label> q;
    set<Label> seen;
    bool digit(int x) const { return 0 <= x && x < b; }
    void add(const Label &u) {
        if (seen.insert(u).second)
            q.push_back(u);
    }
    bool close(const Label &u) const {
        // After the low shift the gap is empty. Before it the gap
        // has one digit. Evolve those numbers by ordinary addition.
        int v = 0;
        for (int j = 1; j < p; j++) {
            auto [a, d] = u[j];
            v = 2 * v + (j <= h ? 1 : b) * a + d;
            if (j < h ? v != 0 : !digit(v))
                return false;
        }
        auto [a, d] = u[0];
        return 2 * v + b * a + d == 0;
    }
    void walk(const Label &u, Label &next, int j, int sum, int first) {
        if (j == p) {
            if (sum == first)
                add(next);
            return;
        }
        auto [a, d] = u[j];
        int x = (sum + d) % b, D = (sum + d) / b;
        for (int f = 0; f <= 1; f++) {
            int y = j == h ? a + f : sum + b * a + f;
            int A = j == h ? sum - b * f : -f;
            if (!digit(y) || A < -1 || A >= b)
                continue;
            next[j] = {A, D};
            walk(u, next, j + 1, x + y, first);
        }
    }
    int solve(int base, string w, const string &c, int odd) {
        b = base;
        p = w.size();
        int start = odd ? w.find('1') : w.rfind('1');
        Label root{};
        for (int i = 0; i < p; i++) {
            int j = (start + i) % p, v = c[j] - '0';
            if (i > 0 && w[j] == '1')
                h = i;
            root[i] = {i > 0 && w[j] == '1' ? b * v - 1 : v - 1, i == 0 ? 1 - b * (1 - v) : v};
        }
        seen.clear();
        q.clear();
        add(root);
        size_t k = 0;
        for (int depth = 0; k < q.size(); depth++) {
            size_t end = q.size();
            if (end > 1000000)
                throw runtime_error("center limit");
            for (; k < end; k++) {
                Label u = q[k], next{};
                if (close(u))
                    return depth;
                auto [a, d] = u[0];
                // Enumerate all q with b | (q+d) and legal high digit.
                for (int q0 = (b - d) % b; q0 <= 2 * b - 2; q0 += b) {
                    for (int f = 0; f <= 1; f++) {
                        int y = q0 + b * a + f;
                        if (!digit(y))
                            continue;
                        for (int x = 0; x < b; x++) {
                            next[0] = {-f, (q0 + d) / b - x};
                            walk(u, next, 1, x + y, q0);
                        }
                    }
                }
            }
        }
        return -1;
    }
};

string neutral(const col::Inward &s, col::Key k) {
    string c;
    col::Key expect = 0;
    for (int i = 0; i < s.p; i++) {
        int j = s.index[i];
        int bit = j < 0 ? int((k >> s.shift[i]) & 1) : s.bits(k, j) - 1;
        if (bit != 0 && bit != 1)
            return {};
        expect |= j < 0 ? s.plain(i, bit, 1 - bit) : s.slot(j, (s.b + 1) * bit - 1, 1 << bit);
        c += char('0' + bit);
    }
    return expect == k ? c : string();
}

// Inverse traversal on *individual* cuts. Solve each ordinary block
// as one binary integer, then try both outer low carries, independently
// for the two overflows. The incoming singleton is never merged.
struct Back : col::Outward {
    using col::Outward::Outward;
    vector<Key> raw;

    Key root(const string &c) const {
        col::Key k = 0;
        for (int i = 0; i < p; i++) {
            int z = c[i] - '0', j = index[i];
            k |= j < 0 ? plain(i, z, 1 - z) : slot(j, (b + 1) * z - 1, 1 << z);
        }
        return Key(k);
    }
    const vector<Key> &previous(Key k) {
        raw.clear();
        for (int j = 0; j < 2; j++) {
            options[j].clear();
            int c = bits(k, j) - 1;
            auto z = read(k, j) - c;
            for (int f = 0; f <= 1; f++) {
                auto q = z + b * f, x = q - b * c;
                if (q >= 0 && q <= 2 * n && x >= -1 && x <= n)
                    block(j, j ? end[0] + 1 : 0, k, q, x, f);
            }
            if (options[j].empty())
                return raw;
        }
        for (auto &v : options[0])
            for (auto &w : options[1]) {
                for (int z = 0; z < 4; z++) {
                    int c = z & 1, d = z >> 1;
                    auto x = v.x + c, y = w.start - x, a = w.x + d, h = v.start - a;
                    if (min({x, y, a, h}) < 0 || max({x, y, a, h}) > n)
                        continue;
                    auto child = v.label | w.label | slot(0, y - v.f + c, 1 << c) |
                                 slot(1, h - w.f + d, 1 << d);
                    raw.push_back(Key(child));
                }
            }
        return raw;
    }
};

struct Wave {
    Seen seen;
    vector<Key> layer, next;
    int distance = 0;
    void reset() {
        distance = 0;
        layer.clear();
        seen.clear();
    }
    void start(Key v) {
        if (seen.take(v))
            layer.push_back(v);
    }
    bool contains(Key v) const {
        auto &table = seen.table;
        if (table.empty())
            return false;
        Key h = (v ^ (v >> 19)) * 0xd6e8feb86659fd93ULL;
        size_t i = (h ^ (h >> 28)) & (table.size() - 1);
        while (table[i]) {
            if (table[i] == v + 1)
                return true;
            i = (i + 1) & (table.size() - 1);
        }
        return false;
    }
    bool visit(Key v, const Wave &other) {
        if (!seen.take(v))
            return false;
        if (seen.count > 80000000)
            throw runtime_error("individual search limit");
        next.push_back(v);
        return other.contains(v);
    }
};

int separate(col::Inward &in, Back &out, const string &c, Totals &t) {
    Wave left, right;
    for (auto e : in.edges(0, true, true))
        left.start(Key(e.to));
    left.distance = 1;
    Key goal = out.root(c);
    if (left.contains(goal))
        return 1;
    right.start(goal);
    while (!left.layer.empty() && !right.layer.empty()) {
        bool forward = 2 * left.seen.count <= right.seen.count;
        auto &q = forward ? left : right;
        ++q.distance;
        q.next.clear();
        for (auto v : q.layer) {
            ++t.outer;
            if (forward) {
                for (auto e : in.edges(v, false, true))
                    if (q.visit(Key(e.to), right))
                        return left.distance + right.distance;
            } else {
                for (auto u : out.previous(v))
                    if (q.visit(u, left))
                        return left.distance + right.distance;
            }
        }
        q.layer.swap(q.next);
    }
    return -1;
}

void odd_period(int p, int lo, int hi) {
    Totals t;
    Small s{};
    for (int a = 1; a <= p / 2; a++) {
        string bits(p, '0');
        bits[p - 1] = bits[p - 1 - a] = '1';
        col::Inward in(bits);
        Back out(bits);
        Wave search;
        for (int b = lo; b <= hi; b++) {
            ++t.jobs;
            in.radix(b);
            out.radix(b);
            search.reset();
            search.layer.push_back(0);
            map<string, int> found;
            while (!search.layer.empty() && search.seen.count < 50000) {
                search.next.clear();
                int w = ++search.distance;
                for (auto k : search.layer)
                    for (auto e : in.edges(k, w == 1, true)) {
                        if ((e.to >> 64) != 0)
                            throw runtime_error("label width");
                        if (!search.seen.take(Key(e.to)))
                            continue;
                        search.next.push_back(Key(e.to));
                        auto c = neutral(in, e.to);
                        if (!c.empty())
                            found[c] = w;
                    }
                search.layer.swap(search.next);
            }
            t.outer += search.seen.count;
            if (!search.layer.empty()) {
                for (int u = 0; u < (1 << p); u++) {
                    string c(p, '0');
                    for (int j = 0; j < p; j++)
                        c[p - 1 - j] += u >> j & 1;
                    if (found.count(c))
                        continue;
                    int w = separate(in, out, c, t);
                    if (w > 0)
                        found[c] = w;
                }
            }
            for (auto [c, w] : found) {
                ++t.active;
                cout << "N " << b << " " << bits << " " << c << " " << w << endl;
                for (int parity : {0, 1}) {
                    int r = s.solve(b, bits, c, parity);
                    t.inner += s.q.size();
                    if (r >= 0) {
                        cout << "H " << b << " " << bits << " " << c << " " << parity << " " << w
                             << " " << r << endl;
                        ++t.hits;
                    }
                }
            }
        }
    }
    t.report(p, lo, hi);
}
} // namespace

int main() try {
    char mode;
    while (cin >> mode) {
        int p, lo, hi;
        if (mode != 'S' || !(cin >> p >> lo >> hi) || lo < 5 || hi < lo ||
            hi > (p == 5   ? 2000000
                  : p == 4 ? 1000001
                           : 100001))
            throw invalid_argument("survey bounds");
        if (p == 4 && lo >= 17)
            four(lo, hi);
        else if (p == 5 || p == 7)
            odd_period(p, lo, hi);
        else
            throw invalid_argument("period");
    }
    return 0;
} catch (exception &e) {
    cerr << e.what() << endl;
    return 1;
}
