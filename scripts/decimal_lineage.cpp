// All same-width sources x' with one gain and T(T(x')) = T(T(x)).
// Their common outer sum (at least 12) also settles the width of parents.
// See docs/decimal-lineage.md for the nine counts and the second width test.
#include "decimal_reach.hpp"

namespace {
using namespace decimal_ancestry;

// High carry toward the front, low carry toward the middle, and input sum.
// At sum nine, both carries must agree with the bits entering from the
// neighbouring columns. Use q=-1 for an impossible alternative.
struct Choice {
    int high, low, q;
    bool followed_by(Choice next) const {
        return (q != 9 || high == next.high) && (next.q != 9 || low == next.low);
    }
};
using Alternatives = std::array<Choice, 2>;

Alternatives decode(int t) {
    if (t == 10)
        return {Choice{0, 1, 9}, Choice{0, 0, -1}};
    if (t == -1)
        return {Choice{1, 0, 9}, Choice{0, 0, -1}};
    return {Choice{0, 0, t}, Choice{1, 1, t + 9}};
}

// N=1 counts all admissible profiles, N=4 counts paths from a parent,
// and N=16 counts profiles admitting a parent just once. In each case
// retain the previous binary choice as part of the state.
template <unsigned N> struct Paths {
    std::array<mpz_class, N * 2> row{};
    Product factor;
    const bool weighted;

    explicit Paths(bool weight) : weighted(weight) {
        row[N + (N == 16)] = 1; // state zero, or its singleton mask
    }

    void advance(Alternatives left, Alternatives right, std::size_t j) {
        std::array<mpz_class, N * 2> next{};
        for (unsigned u = 0; u < 2; ++u) {
            if (j && left[u].q < 0)
                continue;
            for (unsigned v = 0; v < 2; ++v) {
                int q = right[v].q;
                if (q < 0 || (!j ? v != 1 : !left[u].followed_by(right[v])))
                    continue;
                if constexpr (N == 4) {
                    for (auto [src, dst, s] : table[q])
                        mpz_addmul_ui(next[N * v + dst].get_mpz_t(), row[N * u + src].get_mpz_t(),
                                      weighted ? splits(s, !j) : 1);
                } else if constexpr (N == 16) {
                    unsigned mult = weighted ? splits(q, !j) : 1;
                    for (unsigned mask = 1; mask < 16; ++mask)
                        if (row[N * u + mask] != 0) {
                            unsigned dst = masks[q][mask];
                            if (dst)
                                mpz_addmul_ui(next[N * v + dst].get_mpz_t(),
                                              row[N * u + mask].get_mpz_t(), mult);
                        }
                } else {
                    next[v] += row[u] * (weighted ? splits(q, !j) : 1);
                }
            }
        }
        row.swap(next);
        // Long stretches without a common factor make a GCD at every
        // column expensive, especially for the weighted parent paths.
        unsigned interval = N == 4 && weighted ? 1024 : N == 16 ? 128 : 32;
        if ((j + 1) % interval == 0)
            normalize(row, factor);
    }

    mpz_class finish(Alternatives last, int mid) {
        unsigned good = mid < 0 ? 0b1001 : mid % 2 ? 0b1010 : 0b0101;
        mpz_class total = 0;
        for (unsigned u = 0; u < 2; ++u) {
            auto cur = last[u];
            // For even widths the carries meet. For odd widths the
            // central input sum is twice the fixed central digit.
            if (cur.q < 0 || (cur.q == 9 && cur.high != (mid < 0 ? cur.low : int(mid >= 5))))
                continue;
            for (unsigned m = 0; m < N; ++m)
                if (N == 1 || (good & (N == 4 ? (1u << m) : m)))
                    total += row[N * u + m];
        }
        factor.include(total);
        return factor.finish();
    }
};

void solve(const std::string &x) {
    if (x.size() < 2 || x.size() > 100000000 || x.front() == '0' ||
        x.find_first_not_of("0123456789") != std::string::npos)
        throw std::invalid_argument("expected 2 to 100000000 decimal digits without leading zeros");
    std::size_t n = x.size();
    auto sum = [&](std::size_t i) { return x[i] + x[n - 1 - i] - 2 * '0'; };
    if (sum(0) < 12)
        throw std::invalid_argument("outside sum below twelve");
    std::string y(n + 1, '1');
    int carry = 0;
    for (std::size_t i = n; i-- > 0;) {
        int s = sum(i) + carry;
        y[i + 1] = char('0' + s % 10);
        carry = s / 10;
    }
    if (carry != 1)
        throw std::logic_error("expected growth");
    auto p = [&](std::size_t i) { return y[i] + y[n - i] - 2 * '0'; };
    Paths<1> count(false), total(true);
    Paths<4> reached(false), grand(true);
    Paths<16> support(false), mass(true);
    Alternatives left{};
    int t = 0;
    for (std::size_t i = 0; i < n / 2; ++i) {
        int r = p(i) - t;
        if (r < -1 || r > 10)
            throw std::logic_error("label outside range");
        t = r == -1 ? 10 : r == 10 ? -1 : r;
        auto right = decode(t);
        if (sum(i) != right[0].q && sum(i) != right[1].q)
            throw std::logic_error("original sum is missing");
        count.advance(left, right, i);
        total.advance(left, right, i);
        support.advance(left, right, i);
        mass.advance(left, right, i);
        reached.advance(left, right, i);
        grand.advance(left, right, i);
        left = right;
    }
    int mid = n % 2 ? x[n / 2] - '0' : -1;
    if (n % 2 ? p(n / 2) - t != 2 * mid - 9 * (mid >= 5) : y[n / 2] - '0' != t)
        throw std::logic_error("inconsistent middle");
    auto m = total.finish(left, mid), images = count.finish(left, mid),
         s = support.finish(left, mid);
    auto u = mass.finish(left, mid), a = reached.finish(left, mid), b = grand.finish(left, mid);
    if (s > a || a > u || u > m || a > b || s > images || images > m || (s == 0) != (b == 0))
        throw std::logic_error("inconsistent counts");
    std::cout << m << '\n'
              << s << '\n'
              << u << '\n'
              << a << '\n'
              << b << '\n'
              << m - a << '\n'
              << m - u << '\n'
              << images - s << '\n'
              << images << '\n';
}
} // namespace

int main() try {
    std::string x;
    bool found = false;
    while (std::cin >> x) {
        solve(x);
        found = true;
    }
    if (!found || !std::cin.eof() || std::cin.bad())
        throw std::runtime_error("expected decimal input");
    std::cout.flush();
    if (!std::cout)
        throw std::runtime_error("write error");
} catch (const std::exception &e) {
    std::cerr << e.what() << '\n';
    return 1;
}
