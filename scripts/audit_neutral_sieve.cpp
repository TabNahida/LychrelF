// Re-prove only the deletions in a supplied period-four sieve.
// Evaluate the raw step equations at two neighbouring bases instead
// of storing slopes or solving the column sums in reverse.
#include <algorithm>
#include <array>
#include <compare>
#include <cstdint>
#include <iostream>
#include <stdexcept>
#include <vector>

namespace {
using I = std::int64_t;
struct Line {
    I a, b;
    auto operator<=>(const Line &) const = default;
};
Line plus(Line x, int d) { return {x.a + d, x.b + d}; }
Line minus(Line x, Line y) { return {x.a - y.a, x.b - y.b}; }
bool possible(Line x) { return x.a >= 0 || x.b > x.a; }
bool between(Line x, Line top) { return possible(x) && possible(minus(top, x)); }
bool can_vanish(Line x) {
    if (x.a == 0)
        return true;
    if (x.b == x.a)
        return false;
    auto t = -x.a / (x.b - x.a);
    return t >= 1 && x.a + t * (x.b - x.a) == 0;
}

struct Vertex {
    int a, i, f, v, j, z;
    Line d, u;
    auto operator<=>(const Vertex &) const = default;
};
struct Row {
    I x, p, q, r, t, w, U;
};
// x+y, p+q, r+s and t+w are the sums of the four pairs. The last
// sum is fixed by the low shift. Substitute the first seven digits
// forward into this equation to solve for x. All outputs are scaled by 4.
Row at(I b, I sum, I y, I s, int f, int i, int j, int v, int z, int I1, int F, int E, int V, int J,
       int Z) {
    I ordinary1 = f + I1 - b * (i + F);
    I shift = v + s - b * V;
    I ordinary2 = z + J - b * (j + Z);
    I x = sum - 4 * y - 2 * (ordinary1 + shift) - ordinary2;
    I p = x + 4 * (y + f - b * F), q = x + 4 * (y + I1 - b * i);
    I r = p + q + 4 * (v - b * V), w = r + 4 * (s + J - b * j), t = r + 4 * (s + z - b * Z);
    return {x, p, q, r, t, w, p + q - 4 * b * E};
}
struct Check {
    std::vector<Vertex> stack;
    Line base, digit, four;
    bool closed(Vertex node) {
        auto [a, i, f, v, j, z, d, u] = node;
        constexpr I guard = I{1} << 50;
        for (I x : {d.a, d.b, u.a, u.b})
            if (x > guard || x < -guard)
                return false;
        Line first = plus(u, v);
        auto end = [&](I b, I x, I y) { return 4 * x + 2 * z + y - b * (a + 2 * j); };
        if (i == f && between(first, digit) &&
            can_vanish({end(base.a, first.a, d.a), end(base.b, first.b, d.b)}))
            return false;
        for (int choice = 0; choice < 8; choice++) {
            int C = choice & 1, A = choice >> 1 & 1, E = choice >> 2;
            Line y{(C - a) * base.a - d.a + A, (C - a) * base.b - d.b + A}, s = plus(u, E);
            if (!between(y, digit) || !between(s, digit))
                continue;
            for (int mask = 0; mask < 32; mask++) {
                int I1 = mask >> 4, F = mask >> 3 & 1, V = mask >> 2 & 1, J = mask >> 1 & 1,
                    Z = mask & 1;
                Row x = at(base.a, C * base.a - d.a, y.a, s.a, f, i, j, v, z, I1, F, E, V, J, Z);
                Row h = at(base.b, C * base.b - d.b, y.b, s.b, f, i, j, v, z, I1, F, E, V, J, Z);
                if (!between({x.x, h.x}, four) || !between({x.p, h.p}, four) ||
                    !between({x.q, h.q}, four) || !between({x.r, h.r}, four) ||
                    !between({x.t, h.t}, four) || !between({x.w, h.w}, four) ||
                    !possible({x.U + 4, h.U + 4}) || !possible({four.a - x.U, four.b - h.U}))
                    continue;
                if (x.x % 4 || h.x % 4) {
                    // If a fractional digit becomes integral after
                    // a further split, this level cannot reject it.
                    for (int t = 0; t < 4; t++)
                        if ((x.x + t * (h.x - x.x)) % 4 == 0)
                            return false;
                    continue;
                }
                Vertex next{A, I1, F, V, J, Z, {C - x.x / 4, C - h.x / 4}, {x.U / 4, h.U / 4}};
                if (std::find(stack.begin(), stack.end(), next) == stack.end()) {
                    if (stack.size() >= 12000)
                        return false;
                    stack.push_back(next);
                }
            }
        }
        return true;
    }
    bool valid(int r, int mod) {
        I b = 100002 + ((r - 100002) % mod + mod) % mod;
        base = {b, b + mod};
        digit = plus(base, -1);
        four = {4 * digit.a, 4 * digit.b};
        bool odd = r % 2;
        stack.clear();
        stack.push_back(
            {1, 0, 1, odd, odd, !odd, {1 - base.a, 1 - base.b}, odd ? digit : Line{-1, -1}});
        for (size_t pos = 0; pos < stack.size(); pos++)
            if (!closed(stack[pos]))
                return false;
        return true;
    }
};
using Bits = std::vector<unsigned char>;
struct Reverse {
    std::vector<Vertex> seen;
    Line base, digit;
    struct Choice {
        int high, low, e;
        Line sum, res;
    };
    struct Batch {
        std::array<Choice, 8> entries;
        int size = 0;
        bool partial = false;
    };
    // At O the sum of output digits is the buffered H offset
    // plus b*e. Their difference is fixed by the two pairs of
    // ordinary carries. Use the half sum and half difference.
    Batch before(int H, int L, Line offset, int C) const {
        Batch out;
        for (int code = 0; code < 8; code++) {
            int h = code >> 2, l = code >> 1 & 1, e = code & 1;
            Line pair{offset.a + base.a * e, offset.b + base.b * e};
            Line dif{l - H + base.a * (h - L), l - H + base.b * (h - L)};
            Line lo{pair.a + dif.a, pair.b + dif.b}, hi = minus(pair, dif);
            Line max{2 * digit.a, 2 * digit.b};
            if (!between(lo, max) || !between(hi, max))
                continue;
            Line rem{pair.a - base.a * C, pair.b - base.b * C};
            if (!possible(plus(rem, 1)) || !possible(minus(digit, rem)))
                continue;
            if (lo.a % 2 || lo.b % 2) {
                if (!(lo.a % 2 && lo.b % 2))
                    out.partial = true;
                continue;
            }
            Line q{lo.a / 2 - l + base.a * L, lo.b / 2 - l + base.b * L};
            out.entries[out.size++] = {h, l, e, q, rem};
        }
        return out;
    }
    bool check(Vertex n) {
        constexpr I guard = I{1} << 50;
        for (I x : {n.d.a, n.d.b, n.u.a, n.u.b})
            if (x < -guard || x > guard)
                return false;
        if (n.a == n.i && n.i == n.v && n.v == n.f && n.f == n.j && n.j == n.z) {
            Line root = n.a ? plus(base, -2) : Line{};
            if (can_vanish(minus(n.d, root)) && can_vanish(minus(n.u, root)))
                return false;
        }
        auto left = before(n.a, n.f, n.d, n.j), right = before(n.i, n.v, n.u, n.z);
        if ((left.size == 0 && !left.partial) || (right.size == 0 && !right.partial))
            return true;
        if (left.partial || right.partial)
            return false;
        for (int w = 0; w < 4; w++)
            for (int i = 0; i < left.size; i++)
                for (int j = 0; j < right.size; j++) {
                    auto a = left.entries[i], b = right.entries[j];
                    Line x = plus(a.res, w & 1), y = minus(b.sum, x), p = plus(b.res, w >> 1),
                         q = minus(a.sum, p);
                    if (!between(x, digit) || !between(y, digit) || !between(p, digit) ||
                        !between(q, digit))
                        continue;
                    Vertex v{a.high, b.high, a.low,         b.low,
                             w & 1,  w >> 1, plus(y, -a.e), plus(q, -b.e)};
                    if (std::find(seen.begin(), seen.end(), v) == seen.end()) {
                        if (seen.size() >= 1600)
                            return false;
                        seen.push_back(v);
                    }
                }
        return true;
    }
    bool valid(int m, int numerator, int r, int M) {
        int odd = m ? m * m : 1;
        I b = 100002 + (r - 100002 % M + M) % M;
        while ((b - 1) % odd)
            b += M;
        base = {b, b + I(odd) * M};
        digit = plus(base, -1);
        seen.clear();
        if (!m) {
            if (r % 2)
                seen.push_back({0, 1, 1, 0, 1, 0, digit, {-1, -1}});
            else
                seen.push_back({0, 0, 1, 1, 0, 0, {-1, -1}, {-1, -1}});
        } else {
            auto initial = [&](I b) {
                std::array<I, 4> carry{}, value{};
                I d = (b - 1) / m * numerator;
                for (int t = 0; t < 4; t++) {
                    carry[t] = 2 * d / b;
                    value[t] = (2 * d + carry[t]) % b;
                    d = value[t];
                }
                return std::array<I, 6>{
                    carry[0],           carry[1], carry[2], carry[3], value[1] - carry[1],
                    value[3] - carry[3]};
            };
            auto x = initial(base.a), y = initial(base.b);
            for (int i = 0; i < 4; i++)
                if (x[i] != y[i])
                    return false;
            seen.push_back({int(x[0]),
                            int(x[2]),
                            int(x[0]),
                            int(x[2]),
                            int(x[1]),
                            int(x[3]),
                            {x[4], y[4]},
                            {x[5], y[5]}});
        }
        for (size_t t = 0; t < seen.size(); t++)
            if (!check(seen[t]))
                return false;
        return true;
    }
};

int outside(int m) {
    if (m != 0 && m != 5 && m != 15)
        throw std::runtime_error("denominator");
    Bits last(1, m ? m == 5 ? 3 : 15 : 1);
    int level = 1;
    while (std::cin.peek() != EOF) {
        if (level > 22)
            throw std::runtime_error("too many levels");
        int M = 1 << level;
        Bits cur(M);
        if (!std::cin.read(reinterpret_cast<char *>(cur.data()), M))
            throw std::runtime_error("truncated");
        long long cuts = 0, count = 0;
        int bad = M;
#pragma omp parallel reduction(min : bad) reduction(+ : cuts, count)
        {
            Reverse job;
#pragma omp for schedule(dynamic, 64)
            for (int r = 0; r < M; r++) {
                int allow = last[r % (M / 2)];
                if (!m && level >= 3 &&
                    ((r % 8 != 3 && r % 4 != 2) || (level >= 7 && r % 128 == 26)))
                    allow = 0;
                if ((cur[r] & ~allow) || (!m && level < 3 && cur[r] != 1)) {
                    bad = std::min(bad, r);
                    continue;
                }
                int drop = allow ^ cur[r];
                for (int j : {1, 2, 7, 11}) {
                    if (drop & 1) {
                        if (!job.valid(m, j, r, M))
                            bad = std::min(bad, r);
                        cuts += job.seen.size();
                        ++count;
                    }
                    drop >>= 1;
                }
            }
        }
        if (bad != M) {
            std::cerr << "invalid exterior deletion " << m << ' ' << bad << ' ' << M << '\n';
            return 1;
        }
        std::cout << level << ' ' << count << ' ' << cuts << std::endl;
        last.swap(cur);
        level++;
    }
    if (level < 4 || std::cin.bad())
        throw std::runtime_error("missing exterior sieve");
    return 0;
}
bool bit(const Bits &x, int i) { return x[i >> 3] >> (i & 7) & 1; }
} // namespace
int main(int argc, char **argv) {
    if (argc == 2)
        return outside(std::stoi(argv[1]));
    if (argc != 1)
        throw std::runtime_error("arguments");
    Bits parent{0b01001100};
    int k = 4;
    while (std::cin.peek() != EOF) {
        if (k > 29)
            throw std::runtime_error("too many levels");
        int M = 1 << k;
        Bits cur(M / 8);
        if (!std::cin.read(reinterpret_cast<char *>(cur.data()), M / 8))
            throw std::runtime_error("truncated sieve");
        std::vector<int> drop;
        for (int r = 0; r < M; r++) {
            bool allowed = bit(parent, r % (M / 2)) && (k < 7 || r % 128 != 26);
            if (!allowed && bit(cur, r))
                throw std::runtime_error("invalid extension");
            if (allowed && !bit(cur, r))
                drop.push_back(r);
        }
        int failure = M;
        long long total = 0;
#pragma omp parallel reduction(min : failure) reduction(+ : total)
        {
            Check job;
#pragma omp for schedule(dynamic, 64)
            for (int i = 0; i < int(drop.size()); i++) {
                if (!job.valid(drop[i], M))
                    failure = std::min(failure, drop[i]);
                total += job.stack.size();
            }
        }
        if (failure < M) {
            std::cerr << "unjustified deletion " << failure << " modulo " << M << '\n';
            return 1;
        }
        std::cout << k << ' ' << drop.size() << ' ' << total << std::endl;
        parent.swap(cur);
        k++;
    }
    if (k == 4 || std::cin.bad())
        throw std::runtime_error("missing or unreadable data");
}
