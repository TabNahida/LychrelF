// Group positive decimal words by their prescribed opposite sums
// and the untouched middle. Reachability is read from direct additions.
#include <algorithm>
#include <array>
#include <charconv>
#include <cstdint>
#include <iostream>
#include <map>
#include <stdexcept>
#include <string_view>
#include <vector>

namespace {
using Word = std::uint32_t;
using Count = std::uint64_t;
struct Row {
    Word size = 0, hit = 0, palindrome = 0, image = 0;
};
struct Census {
    Count groups = 0, tight = 0, reached = 0, roots = 0, nonpal = 0;
    Word max_hit = 0, max_size = 0;
};

Word power(Word x, int n) {
    Word y = 1;
    while (n-- > 0)
        y *= x;
    return y;
}
Word rev(Word x) {
    Word r = 0;
    while (x) {
        r = 10 * r + x % 10;
        x /= 10;
    }
    return r;
}
Word fib(int n) {
    Word a = 0, b = 1;
    for (int i = 0; i < n; ++i) {
        Word s = a + b;
        a = b;
        b = s;
    }
    return a;
}

struct Group {
    Word size = 0, hit = 0, widths = 0;
};
using Targets = std::map<Word, Group>;
void totals(const Targets &all) {
    struct Maximum {
        Word hit = 0, target = 0, size = 0, widths = 0;
        Count targets = 0, mixed = 0;
    };
    std::array<Maximum, 16> best{};
    Word last = 0;
    for (auto [target, g] : all) {
        if (g.widths > 2 || g.size == 0 || g.size > 32768)
            throw std::logic_error("bad group");
        Word k = 0;
        while ((1u << k) < g.size)
            ++k;
        if (g.hit > fib(k + 2))
            throw std::logic_error("combined bound failed");
        last = std::max(k, last);
        for (; k < best.size(); ++k) {
            auto &w = best[k];
            w.mixed += g.widths == 2;
            if (!w.targets || g.hit > w.hit) {
                w.hit = g.hit;
                w.target = target;
                w.size = g.size;
                w.widths = g.widths;
            }
            ++w.targets;
        }
    }
    for (Word k = 0; k <= last; ++k) {
        const auto &w = best[k];
        std::cout << "T " << k << ' ' << w.targets << ' ' << w.mixed << ' ' << w.hit << ' '
                  << w.target << ' ' << w.size << ' ' << w.widths << '\n';
    }
}

// Each field of the key is either one opposite sum or a middle digit.
// Decode the group size independently from the input enumeration.
void collect(int n, int d, const std::vector<unsigned char> &seen, Targets &all) {
    Word lo = power(10, n - 1), hi = 10 * lo;
    Word scale = power(10, n - 2 * d);
    std::vector<Row> rows(power(19, d) * scale);
    for (Word y = lo; y < hi; ++y) {
        Word a = y, place = lo, key = 0;
        for (int j = 0; j < d; ++j) {
            key = 19 * key + a / place + a % 10;
            a = (a % place) / 10;
            place /= 100;
        }
        Row &r = rows[key * scale + a];
        ++r.size;
        r.hit += seen[y] != 0;
        Word z = rev(y);
        r.palindrome += z == y;
        if (!r.image)
            r.image = y + z;
        if (r.image != y + z)
            throw std::logic_error("different images");
    }
    std::array<std::array<Census, 5>, 5> count{};
    for (Word key = 0; key < rows.size(); ++key) {
        const Row &r = rows[key];
        Word q = key / scale, splits = 1;
        int binary = 0, wide = 0;
        for (int i = d; i > 0; --i) {
            Word s = q % 19;
            q /= 19;
            Word m = std::min(s + 1 - Word(i == 1), 19 - s);
            splits *= m;
            binary += m == 2;
            wide += m >= 3;
        }
        if (r.size != splits)
            throw std::logic_error("wrong split product");
        if (!splits)
            continue;
        if (d == n / 2 && r.image < seen.size()) {
            auto &g = all[r.image];
            ++g.widths;
            g.size += splits;
            g.hit += r.hit;
        }
        Word bound = power(2, wide) * fib(binary + 2);
        if (r.hit > bound || r.palindrome > 1)
            throw std::logic_error("bound failed");
        auto &c = count[binary][wide];
        ++c.groups;
        c.tight += r.hit == bound;
        c.reached += r.hit;
        c.roots += r.size - r.hit;
        c.nonpal += r.size - r.palindrome;
        c.max_hit = std::max(c.max_hit, r.hit);
        c.max_size = std::max(c.max_size, r.size);
    }
    for (int b = 0; b <= d; ++b)
        for (int j = 0; j <= d - b; ++j) {
            auto &c = count[b][j];
            if (c.groups)
                std::cout << n << ' ' << d << ' ' << b << ' ' << j << ' ' << c.groups << ' '
                          << c.tight << ' ' << c.reached << ' ' << c.roots << ' ' << c.nonpal << ' '
                          << c.max_hit << ' ' << c.max_size << '\n';
        }
}
} // namespace

int main(int argc, char **argv) try {
    int n = 0;
    if (argc != 2)
        throw std::invalid_argument("usage: decimal_proportion 2..9");
    std::string_view arg = argv[1];
    auto [p, ec] = std::from_chars(arg.begin(), arg.end(), n);
    if (ec != std::errc{} || p != arg.end() || n < 2 || n > 9)
        throw std::invalid_argument("expected a width between 2 and 9");
    Word stop = power(10, n);
    std::vector<unsigned char> seen(stop);
    for (Word x = 1; x < stop; ++x) {
        Word y = x + rev(x);
        if (y < stop)
            seen[y] = 1;
    }
    Targets all;
    for (Word y = 1; y <= 9; ++y)
        all[2 * y] = {1, Word(seen[y]), 1};
    // All central lengths through seven digits. At eight and nine digits
    // keep all but at most the central digit in the prescribed pairs.
    for (int k = 2; k <= n; ++k)
        for (int d = k > 7 ? k / 2 : 1; d <= k / 2; ++d)
            collect(k, d, seen, all);
    totals(all);
    std::cout.flush();
    if (!std::cout)
        throw std::runtime_error("write failed");
} catch (const std::exception &e) {
    std::cerr << e.what() << '\n';
    return 1;
}
