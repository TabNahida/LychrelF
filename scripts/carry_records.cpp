// Invert the two integer recurrences of RecoverFraction.lean on all
// chronological carry codes that pass a necessary paired-column test.
// Usage: carry_records < jobs   (one "delay width" pair per line)
#include <algorithm>
#include <array>
#include <cstdint>
#include <exception>
#include <iostream>
#include <stdexcept>
#include <vector>

namespace {
using Int = std::int64_t;
constexpr int maxWidth = 30;
using Tape = std::array<Int, maxWidth + 1>;
struct Weight {
    Int num = 0, den = 0;
    Weight operator+(Weight v) const { return {num + v.num, den + v.den}; }
    Weight operator-(Weight v) const { return {num - v.num, den - v.den}; }
    Weight operator*(Int x) const { return {num * x, den * x}; }
};
struct Search {
    int n, p, m;
    Tape codes{}, word{};
    std::array<std::vector<Weight>, maxWidth> price;
    std::uint64_t examined = 0, integral = 0, solved = 0;

    // Outgoing high codes include the final carry as bit zero.
    int pre(int i) const { return i >= 0 && i < n ? int(codes[i] >> 1) : 0; }
    int last(int i) const { return i >= 0 && i < n ? int(codes[i] & 1) : 0; }

    Weight close() const {
        int t = (n + 1) / 2;
        std::array<Weight, maxWidth> row{};
        row[0] = {0, 1};
        Int k = 1;
        for (int i = 0; i < t; ++i) {
            int z = n - 1 - i;
            Int q = m * (last(i) + last(z)) + pre(i + 1) + pre(z + 1);
            Int h = m * (last(i - 1) + last(z - 1)) + pre(i) + pre(z);
            row[i + 1] = row[i] + Weight{q, h} * k;
            if (i)
                row[i + 1] = row[i + 1] - row[i - 1] * (Int(m) * m);
            k *= m;
        }
        return row[t] - row[n - 1 - t] * (n % 2 ? Int(m) * m : m);
    }

    bool digits(Int b) {
        Int l = 0;
        word[0] = 1;
        for (int i = 0; i < n; ++i) {
            int j = n - 1 - i;
            Int y = l - last(j + 1) + b * last(j);
            Int start = y + b * (pre(i) + pre(j)) - pre(i + 1) - pre(j + 1);
            if (start < 0 || start % m)
                return false;
            Int low = start / m - word[i];
            if (low < 0 || low >= b || (j <= i && word[j] != low))
                return false;
            word[j] = low;
            Int high = y + last(i + 1) - b * last(i);
            if (high < 0 || high >= b || (i + 1 >= j && i + 1 < n && word[i + 1] != high))
                return false;
            word[i + 1] = high;
            l = low;
        }
        if (word[n])
            return false;
        Tape a = word, z{};
        for (int bit = m; bit; bit >>= 1) {
            Int carry = 0;
            for (int i = n - 1; i >= 0; --i) {
                Int sum = a[i] + a[n - 1 - i] + carry;
                carry = sum >= b;
                if (bool(codes[i] & bit) != bool(carry))
                    return false;
                z[i] = sum - b * carry;
            }
            if (carry != (bit == 1))
                return false;
            a = z;
        }
        return std::equal(a.begin(), a.begin() + n, word.begin() + 1);
    }

    void test(Weight v) {
        ++examined;
        if (!v.den)
            throw std::logic_error("zero denominator");
        if (v.den < 0)
            v = {-v.num, -v.den};
        if (v.num < m * v.den || v.num % v.den)
            return;
        Int b = v.num / v.den;
        ++integral;
        if (!digits(b))
            return;
        ++solved;
        std::cout << "W " << p << ' ' << n << ' ' << b;
        for (int i = 0; i < n; i++)
            std::cout << ' ' << word[i];
        std::cout << '\n';
    }

    void pair(int i, Weight v, int fixed, int bits) {
        int j = n - 1 - i;
        if (i > j) {
            if ((int(codes[i]) & fixed) == bits)
                test(v);
            return;
        }
        // Incoming low word is the preceding outward low word.
        int f = int(codes[j + 1]);
        for (int a = 0; a < 2 * m; ++a) {
            if ((a & fixed) != bits)
                continue;
            codes[i] = a;
            auto w = v + price[i][a];
            if (i == j) {
                test(w);
                continue;
            }
            codes[j] = a;
            pair(i + 1, w + price[j][a], 0, 0);
            // At the first unequal outgoing carries the sum must be
            // b-1. Until the incoming carries agree it stays b-1.
            // The forced high incoming bits are checked one cut later.
            int diff = a ^ f;
            for (int bit = 1; bit < 2 * m; bit *= 2)
                if (diff & bit) {
                    int mask = 0, k = bit;
                    for (; k && (diff & k); k >>= 1)
                        mask |= k;
                    int next = mask | k;
                    codes[j] = a ^ mask;
                    pair(i + 1, w + price[j][a ^ mask], next, a & next);
                }
        }
    }

    void run(int delay, int width) {
        if (delay < 2 || delay > 14 || width < 2 || width > maxWidth ||
            (delay - 1) * ((width + 1) / 2 + 1) > 52 || delay * (width - 2) > 56)
            throw std::invalid_argument("job outside integer or word bounds");
        n = width;
        p = delay;
        m = 1 << (p - 1);
        codes[0] = codes[n - 1] = 1;
        Weight base = close();
        for (int i = 1; i < n - 1; i++) {
            codes[i] = 2;
            Weight hi = close() - base;
            codes[i] = 1;
            Weight lo = close() - base;
            codes[i] = 0;
            for (int d = 0; d < 2 * m; d++)
                price[i].push_back(hi * (d >> 1) + lo * (d & 1));
        }
        pair(1, base, 0, 0);
        std::cout << "Z " << p << ' ' << n << ' ' << examined << ' ' << integral << ' ' << solved
                  << '\n'
                  << std::flush;
    }
};
} // namespace
int main() {
    int p, d;
    try {
        while (std::cin >> p) {
            if (!(std::cin >> d))
                return 2;
            Search().run(p, d);
        }
    } catch (const std::exception &e) {
        std::cerr << e.what() << '\n';
        return 2;
    }
    return std::cin.eof() ? 0 : 2;
}
