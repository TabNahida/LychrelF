// Exhaustive fixed-width check. Enumerate the original chunk lengths,
// compute ordinary digit additions, then deduplicate the actual outputs.
// No use of the generating functions or the height reduction rule.
#include <algorithm>
#include <charconv>
#include <cstdint>
#include <iostream>
#include <set>
#include <stdexcept>
#include <string>
#include <string_view>
#include <vector>

namespace {
using Shape = std::vector<int>;
using Words = std::set<std::string>;

std::string encode(const Shape &a, int b) {
    std::string x;
    for (size_t i = 0; i < a.size(); ++i) {
        bool second = i % 2;
        x.push_back(second ? b - 2 : 1);
        x.push_back(second ? b - 1 : 0);
        x.append(a[i] - 2, second ? 0 : b - 1);
    }
    return x;
}

std::string next(const std::string &x, int b) {
    std::string y(x.size(), 0);
    int c = 0;
    for (size_t j = 0; j < x.size(); ++j) {
        size_t i = x.size() - 1 - j;
        int z = x[i] + x[j] + c;
        c = z >= b;
        y[i] = z - b * c;
    }
    if (c)
        y.insert(y.begin(), 1);
    return y;
}

struct Analysis {
    bool local = true, admissible = true;
    Shape updated;
    explicit Analysis(const Shape &a) {
        int left = 0, right = 0, prev = 0;
        for (size_t i = 0; i < a.size(); ++i) {
            int r = a[a.size() - 1 - i];
            right += r;
            local &= right >= left + 4;
            left += a[i];
            local &= left + 1 >= right;
            admissible &= a[i] + r >= 7;
            int cut = std::max(left, right) + (i + 1 == a.size());
            updated.push_back(cut - prev);
            prev = cut;
        }
        admissible &= local;
    }
};

struct Census {
    int b, round;
    Words words;
    uint64_t total = 0, first = 0;
    explicit Census(int r) : b(1 << r), round(r + 1) {}

    void visit(Shape &a, int budget) {
        if (budget == 0 && a.size() % 2 == 0) {
            ++total;
            auto x = encode(a, b);
            auto y = x;
            for (int j = 0; j < round; ++j)
                y = next(y, b);
            Analysis c(a);
            bool hit = y == encode(c.updated, b);
            if (hit != c.local)
                throw std::runtime_error("one-round comparison");
            first += hit;
            if (c.admissible) {
                if (!Analysis(c.updated).admissible)
                    throw std::runtime_error("closure");
                if (!words.insert(std::move(x)).second)
                    throw std::runtime_error("nonunique parsing");
            }
            return;
        }
        for (int t = 3; t <= budget; ++t) {
            a.push_back(t);
            visit(a, budget - t);
            a.pop_back();
        }
    }

    void audit(int d) {
        Shape a;
        visit(a, d);
        std::cout << d << " " << total << " " << first;
        for (int i = 0; i <= std::max(0, d - 8); ++i) {
            std::cout << " " << words.size();
            for (int j = 0; j < round; ++j) {
                Words after;
                for (const auto &x : words) {
                    if (static_cast<int>(x.size()) != d + i ||
                        std::equal(x.begin(), x.end(), x.rbegin()))
                        throw std::runtime_error("width or palindrome");
                    after.insert(next(x, b));
                }
                if (j != round - 1 && words.size() != after.size())
                    throw std::runtime_error("premature coincidence");
                if (i >= d - 8 && words.size() != after.size())
                    throw std::runtime_error("late coincidence");
                words.swap(after);
            }
        }
        std::cout << "\n";
    }
};

int parameter(std::string_view s, int lo, int hi) {
    int v;
    auto [p, err] = std::from_chars(s.data(), s.data() + s.size(), v);
    if (err != std::errc{} || p != s.data() + s.size() || v < lo || v > hi)
        throw std::runtime_error("parameter out of range");
    return v;
}
} // namespace

int main(int argc, char **argv) {
    try {
        if (argc != 3)
            throw std::runtime_error("usage: power_cuts exponent[1..6] width[7..45]");
        int r = parameter(argv[1], 1, 6), limit = parameter(argv[2], 7, 45);
        for (int d = 6; d <= limit; ++d)
            Census(r).audit(d);
        return 0;
    } catch (const std::exception &e) {
        std::cerr << e.what() << "\n";
        return 1;
    }
}
