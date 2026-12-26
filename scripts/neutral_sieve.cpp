// Outer approximations for all bases in a dyadic residue class.
// A return value of false always keeps the entire class, including at
// a state limit or a division with a non-integral slope.
#include <algorithm>
#include <array>
#include <bit>
#include <compare>
#include <cstdint>
#include <iostream>
#include <numeric>
#include <stdexcept>
#include <vector>
namespace {
using namespace std;
using I = int64_t;
struct A {
    I x, s;
    A(I x = 0, I s = 0) : x(x), s(s) {}
    auto operator<=>(const A &) const = default;
    bool canzero() const { return x == 0 || (s && x % s == 0 && x / s < 0); }
    bool canpos() const { return x >= 0 || s > 0; }
    bool divisible(I d) const { return x % gcd(s, d) == 0; }
};
A operator+(A x, A y) { return {x.x + y.x, x.s + y.s}; }
A operator-(A x, A y) { return {x.x - y.x, x.s - y.s}; }
A operator*(A x, I a) { return {a * x.x, a * x.s}; }
A operator/(A x, I a) { return {x.x / a, x.s / a}; }

struct Node {
    int a, f, i, v, j, z;
    A d, u;
    auto operator<=>(const Node &) const = default;
};
struct Search {
    A b, n;
    size_t cap = 416;
    vector<Node> states;
    array<int, 4096> slots{};
    vector<int> used;
    void add(Node k) {
        if (states.size() > cap)
            return;
        uint64_t x = uint64_t(k.d.x) * 13331 + k.u.x;
        x = x * 100003 + k.u.s * 67 + k.d.s;
        x = x * 64 + (k.a + 2 * k.f + 4 * k.i + 8 * k.v + 16 * k.j + 32 * k.z);
        int j = (x * 0x9e3779b97f4a7c15ULL) >> 52;
        while (slots[j]) {
            if (states[slots[j] - 1] == k)
                return;
            j = (j + 1) % slots.size();
        }
        states.push_back(k);
        slots[j] = states.size();
        used.push_back(j);
    }
    bool dig(A d) const { return d.canpos() && (n - d).canpos(); }
    bool scaled(A d) const { return d.canpos() && (n * 4 - d).canpos(); }
    // a,i,j are high outgoing carries at L,O,O, d is the offset at L,
    // u is the high offset at H, f,v,z are the low incoming bits O,H,O.
    bool inner_step(Node m) {
        // Even for a spurious path, keep all temporary coefficients
        // strictly below the signed arithmetic limits.
        constexpr I limit = I(1) << 48;
        for (I t : {m.d.x, m.d.s, m.u.x, m.u.s})
            if (t < -limit || t > limit)
                return false;
        A s = m.u + m.v, t = s * 2 - b * m.j + m.z;
        if (m.i == m.f && dig(s) && (t * 2 - b * m.a + m.d).canzero())
            return false;
        for (int C = 0; C < 2; C++) {
            A q = b * C - m.d;
            if (!q.canpos() || !(n * 2 - q).canpos())
                continue;
            for (int e0 = 0; e0 <= 1; e0++) {
                A y0 = q - b * m.a + e0;
                if (!dig(y0))
                    continue;
                for (int e2 = 0; e2 <= 1; e2++) {
                    A y2 = m.u + e2;
                    if (!dig(y2))
                        continue;
                    for (int mask = 0; mask < 32; mask++) {
                        int e1 = mask & 1, c1 = mask >> 1 & 1, c2 = mask >> 2 & 1,
                            e3 = mask >> 3 & 1, c3 = mask >> 4 & 1;
                        // Solve the last ordinary column, the high shift and the
                        // first ordinary column in reverse. Work in quarter units.
                        A Q3 = (q + b * (c3 + m.j) - e3 - m.z) * 2;
                        A Q2 = Q3 - (y2 + m.v - b * c2) * 4;
                        A Q1 = (Q2 - (A(m.f + e1) - b * (m.i + c1)) * 4) / 2;
                        if (!Q1.divisible(4))
                            continue;
                        A X0 = Q1 - y0 * 4;
                        A Y1 = Q1 + (A(e1) - b * m.i) * 4;
                        A Y3 = Q3 + (A(e3) - b * m.j) * 4;
                        A U = Q2 - b * (4 * e2);
                        if (!scaled(X0) || !scaled(Y1) || !scaled(Q2 - Y1) ||
                            !scaled(Q3 - y2 * 4) || !scaled(Y3) || !scaled(q * 4 - Y3) ||
                            !(U + 4).canpos() || !(n * 4 - U).canpos())
                            continue;
                        if (Q1.s % 4)
                            return false;
                        add({e0, c1, e1, c2, e3, c3, C - X0 / 4, U / 4});
                    }
                }
            }
        }
        return true;
    }
    // exterior data reinterpretation: (a,f) and (i,v) are O pairs
    // (high,low), (d,j) and (u,z) are H (offset,low).
    struct Opt {
        int high, low, bit;
        A q, x;
    };
    vector<Opt> opts[2];
    bool undo(vector<Opt> &rows, int H, int C, A Z, int D) {
        rows.clear();
        for (int e = 0; e < 2; e++) {
            A q1 = Z + b * e, x = q1 - b * D;
            if (!q1.canpos() || !(n * 2 - q1).canpos() || !(x + 1).canpos() || !(n - x).canpos())
                continue;
            for (int pin = 0; pin < 2; pin++)
                for (int h = 0; h < 2; h++) {
                    A twice = q1 + b * (C + h) - H - pin;
                    if (!twice.divisible(2))
                        continue;
                    A twice_low = twice + (A(pin) - b * C) * 2,
                      twice_high = twice + (A(H) - b * h) * 2;
                    if (!twice_low.canpos() || !(n * 2 - twice_low).canpos() ||
                        !twice_high.canpos() || !(n * 2 - twice_high).canpos())
                        continue;
                    if (twice.s % 2)
                        return false;
                    rows.push_back({h, pin, e, twice / 2, x});
                }
        }
        return true;
    }
    bool outer_step(Node m) {
        constexpr I bound = I{1} << 48;
        for (I v : {m.d.x, m.d.s, m.u.x, m.u.s})
            if (v < -bound || v > bound)
                return false;
        if (!m.a && !m.f && !m.i && !m.v && !m.j && !m.z && m.d.canzero() && m.u.canzero())
            return false;
        if (m.a && m.f && m.i && m.v && m.j && m.z && (m.d - b + 2).canzero() &&
            (m.u - b + 2).canzero())
            return false;
        bool a = undo(opts[0], m.a, m.f, m.d, m.j);
        if (a && opts[0].empty())
            return true;
        bool d = undo(opts[1], m.i, m.v, m.u, m.z);
        if (d && opts[1].empty())
            return true;
        if (!a || !d)
            return false;
        for (auto v : opts[0])
            for (auto w : opts[1])
                for (int j = 0; j <= 1; j++)
                    for (int z = 0; z <= 1; z++) {
                        A x = v.x + j, y = w.q - x, p = w.x + z, r = v.q - p;
                        if (dig(x) && dig(y) && dig(p) && dig(r))
                            add({v.high, v.low, w.high, w.low, j, z, y - v.bit, r - w.bit});
                    }
        return true;
    }

    bool outer(int m, int j) {
        cap = 1500;
        states.clear();
        for (int pos : used)
            slots[pos] = 0;
        used.clear();
        if (m == 0) {
            // Outside of NeutralFour, with the L-shift carry normalized to 0.
            int c = b.x % 2;
            add({0, 1, c, 1 - c, c, 0, b * c - 1, -1});
        } else {
            int a = 2 * j >= m, s = 2 * j % m, e = 2 * s >= m, t = 2 * s % m, i = 2 * t >= m,
                y = 2 * t % m, z = 2 * y >= m;
            add({a, a, i, i, e, z, n / m * t - e, n / m * j - z});
        }
        for (size_t i = 0; i < states.size(); ++i)
            if (states.size() > cap || !outer_step(states[i]))
                return false;
        return true;
    }
    void init(I r, I m, int threshold) {
        I a = r;
        if (a < threshold)
            a += ((threshold - a + m - 1) / m) * m;
        b = A(a, m);
        n = b - 1;
    }
};

// One byte per residue b modulo 2^k. Four bits select the possible
// reduced numerators for a uniform strip. For a neutral strip use bit 0.
int exterior(int kmax, int m) {
    if (kmax < 3 || kmax > 22 || (m != 0 && m != 5 && m != 15))
        throw invalid_argument("outer exponent 3..22, denominator 0, 5 or 15");
    constexpr int numerators[] = {1, 2, 7, 11};
    const int factor = m ? m * m : 1;
    vector<unsigned char> previous(1);
    previous[0] = m == 0 ? 1 : m == 5 ? 3 : 15;
    for (int k = 1; k <= kmax; k++) {
        int M = 1 << k, surviving = 0, limited = 0;
        long long nodes = 0;
        vector<unsigned char> current(M);
#pragma omp parallel reduction(+ : surviving, limited, nodes)
        {
            Search probe;
#pragma omp for schedule(dynamic, 64)
            for (int r = 0; r < M; r++) {
                int mask = previous[r % (M / 2)];
                if (!mask)
                    continue;
                if (!m) {
                    if (k < 3) {
                        current[r] = 1;
                        ++surviving;
                        continue;
                    }
                    if ((r % 8 != 3 && r % 4 != 2) || (k >= 7 && r % 128 == 26))
                        continue;
                }
                I a = r;
                while ((a - 1) % factor)
                    a += M;
                probe.init(a, I(M) * factor, 100002);
                for (int u = 0; u < 4; u++)
                    if (mask & (1 << u)) {
                        if (!probe.outer(m, numerators[u]))
                            current[r] |= 1 << u;
                        limited += probe.states.size() > probe.cap;
                        nodes += probe.states.size();
                    }
                surviving += current[r] != 0;
            }
        }
        cout.write(reinterpret_cast<char *>(current.data()), M).flush();
        if (!cout)
            throw runtime_error("write");
        cerr << m << ' ' << k << ' ' << surviving << ' ' << limited << ' ' << nodes << '\n';
        previous.swap(current);
    }
    return 0;
}
// Refine only work that was unresolved on the parent progression.
// A discharged state keeps the same complete list of successors
// on restriction, possibly with some spurious extra edges.
using Levels = vector<vector<unsigned char>>;
struct Tree : Search {
    array<vector<Node>, 31> pending;
    Levels &data;
    int last;
    Tree(Levels &dest, int last) : data(dest), last(last) { cap = 1500; }
    void mark(int r, int k) { data[k][r >> 3] |= 1u << (r & 7); }
    void keep_all(int r, int k) {
        for (int l = k; l <= last; l++)
            for (int i = r; i < 1 << l; i += 1 << k)
                mark(i, l);
    }
    void descend(int r, int k, bool fresh) {
        if (k >= 7 && r % 128 == 26)
            return;
        int M = 1 << k;
        init(r, M, 100002);
        states.clear();
        for (int j : used)
            slots[j] = 0;
        used.clear();
        if (fresh) {
            int c = r & 1;
            add({1, 1, 0, c, c, 1 - c, 1 - b, b * c - 1});
        } else {
            I parent = b.x - M / 2 >= 100002;
            auto lift = [&](A x) { return A(x.x + parent * x.s, 2 * x.s); };
            for (Node v : pending[k - 1]) {
                v.d = lift(v.d);
                v.u = lift(v.u);
                add(v);
            }
        }
        auto &wait = pending[k];
        wait.clear();
        for (size_t i = 0; i < states.size(); i++) {
            if (states.size() > cap) {
                keep_all(r, k);
                return;
            }
            Node v = states[i];
            if (!inner_step(v)) {
                constexpr I bound = I(1) << 48;
                for (I x : {v.d.x, v.d.s, v.u.x, v.u.s})
                    if (x < -bound || x > bound) {
                        keep_all(r, k);
                        return;
                    }
                if (k == last || k < 12) {
                    mark(r, k);
                    return;
                }
                wait.push_back(v);
            }
        }
        if (wait.empty())
            return;
        mark(r, k);
        descend(r, k + 1, false);
        descend(r + M, k + 1, false);
    }
};
int center(int last) {
    if (last < 4 || last > 29)
        throw invalid_argument("expected final exponent in [4,29]");
    Levels data(last + 1);
    data[3] = {0b01001100};
    for (int k = 4; k <= last; k++)
        data[k].resize(1 << (k - 3));
    int start = min(last, 12);
    for (int k = 4; k <= start; k++) {
// Distinct workers own disjoint bytes, even at deeper levels.
#pragma omp parallel
        {
            Tree probe(data, last);
#pragma omp for schedule(dynamic, 1)
            for (int j = 0; j < (1 << (k - 3)); j++)
                for (int i = 0; i < 8; i++)
                    if (data[k - 1][j % (1 << (k - 4))] >> i & 1)
                        probe.descend(8 * j + i, k, true);
        }
    }
    for (int k = 4; k <= last; k++) {
        int count = 0;
        for (unsigned char c : data[k])
            count += std::popcount(c);
        cout.write(reinterpret_cast<char *>(data[k].data()), data[k].size());
        if (!cout)
            throw runtime_error("write");
        cerr << k << ' ' << count << '\n';
    }
    return 0;
}
} // namespace

int main(int argc, char **argv) {
    if (argc == 3)
        return exterior(std::stoi(argv[1]), std::stoi(argv[2]));
    return center(argc == 2 ? std::stoi(argv[1]) : 0);
}
