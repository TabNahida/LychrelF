// Independent check of the two-step decimal shift family.
// Recompute a whole outside window at each decision. Each iteration
// runs the high addition twice with boundary carries 0 and 1, and
// keeps only the common prefix. Closed words use decimal long addition.
#include <algorithm>
#include <charconv>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <string>
#include <string_view>
#include <vector>
#include <omp.h>

namespace {
using Count = std::uint64_t;
using Bytes = std::vector<unsigned char>;
struct Pair {
    std::string left, right;
    bool nine;
    Pair more(int k) const {
        auto x = *this;
        const std::string z(k, nine ? '9' : '0');
        x.left += z;
        x.right += z;
        return x;
    }
    Pair change() const {
        if (nine)
            return {left + "8864954", right + "5405311", false};
        return {left + "1135045", right + "4594688", true};
    }
};
struct Record {
    Count tested = 0, trees = 0, before = 0, after = 0;
    int longest = 0;
    void combine(const Record &o) {
        tested += o.tested;
        trees += o.trees;
        before += o.before;
        after += o.after;
        longest = std::max(longest, o.longest);
    }
};

struct Audit {
    int time, limit;
    Record stats;
    Bytes a, b, s, lo, hi, left, right;
    explicit Audit(int t)
        : time(t), limit(4 * t + 80), a(limit * 2 + t + 8), b(a.size()), s(limit + 2),
          lo(limit + 2), hi(limit + 2), left(limit + 2), right(limit + 2) {}

    bool settled(const Pair &p) {
        int n = p.left.size();
        if (n > limit)
            std::abort();
        for (int j = 0; j < n; ++j) {
            left[j] = p.left[j] - '0';
            right[j] = p.right[j] - '0';
        }
        for (int t = 0; t <= time; ++t) {
            if (std::equal(left.begin(), left.begin() + n, right.begin()))
                return false;
            if (t == time)
                break;
            for (int j = 0; j < n; ++j)
                s[j] = left[j] + right[j];
            unsigned u = 0;
            for (int j = 0; j < n; ++j) {
                u += s[j];
                right[j] = u % 10;
                u /= 10;
            }
            unsigned l = 0, h = 1;
            for (int j = n; j > 0; --j) {
                l += s[j - 1];
                h += s[j - 1];
                lo[j] = l % 10;
                hi[j] = h % 10;
                l /= 10;
                h /= 10;
            }
            if (l != h)
                return false;
            lo[0] = hi[0] = l;
            int common = 0;
            while (common < n && lo[1 - l + common] == hi[1 - l + common]) {
                left[common] = lo[1 - l + common];
                ++common;
            }
            n = common;
        }
        return true;
    }
    // With a longer prefix every already proved unequal pair is
    // still present. Find the first safe run by exponential search.
    int threshold(const Pair &p) {
        int no = -1, yes = 0;
        if (!settled(p)) {
            no = 0;
            yes = 1;
            while (!settled(p.more(yes))) {
                no = yes;
                yes = std::min(2 * yes, limit - int(p.left.size()));
                if (yes <= no)
                    std::abort();
            }
            while (yes - no > 1) {
                int mid = (yes + no) / 2;
                if (settled(p.more(mid)))
                    yes = mid;
                else
                    no = mid;
            }
        }
        ++stats.trees;
        stats.longest = std::max(stats.longest, int(p.left.size()) + yes);
        return yes;
    }
    void finish(const Pair &p) {
        const int d = p.left.size();
        for (int mid = 0; mid <= 1; ++mid) {
            int n = d * 2 + mid;
            for (int j = 0; j < d; ++j) {
                a[j] = p.right[j] - '0';
                a[n - 1 - j] = p.left[j] - '0';
            }
            if (mid)
                a[d] = p.nine ? 9 : 0;
            ++stats.tested;
            stats.before += n;
            for (int t = 0; t <= time; ++t) {
                int i = 0;
                while (i < n / 2 && a[i] == a[n - 1 - i])
                    ++i;
                if (i == n / 2) {
                    std::cerr << "palindrome at " << t << " starting with " << p.left << "\n";
                    std::exit(1);
                }
                if (t == time)
                    break;
                unsigned carry = 0;
                for (int j = 0; j < n; ++j) {
                    unsigned digit = a[j] + a[n - 1 - j] + carry;
                    carry = (digit >= 10);
                    b[j] = digit - carry * 10;
                }
                if (carry)
                    b[n++] = carry;
                a.swap(b);
            }
            stats.after += n;
        }
    }

    void branch(Pair p) {
        int d = p.left.size();
        for (;; ++d) {
            if (settled(p)) {
                ++stats.trees;
                stats.longest = std::max(stats.longest, d);
                return;
            }
            finish(p);
            branch(p.change());
            p.left.push_back(p.nine ? '9' : '0');
            p.right.push_back(p.left.back());
        }
    }
};
void verify(int blocks, int time, int threads) {
    Pair p{"1135045", "4594688", true};
    Audit a(time);
    int k = a.threshold(p);
    // Only the first run is divided between workers.
#pragma omp parallel num_threads(threads)
    {
        Audit test(time);
#pragma omp for schedule(dynamic, 1)
        for (int j = 0; j < k; ++j) {
            auto x = p.more(j);
            test.finish(x);
            if (blocks == 1)
                continue;
            auto y = x.change();
            if (!blocks)
                test.branch(y);
            else {
                int l = test.threshold(y);
                for (int z = 0; z < l; ++z)
                    test.finish(y.more(z));
            }
        }
#pragma omp critical
        a.stats.combine(test.stats);
    }
    const auto &r = a.stats;
    std::cout << blocks << " " << time << " " << r.tested << " " << r.trees << " " << r.longest
              << " " << r.before << " " << r.after << "\n";
}
} // namespace
int main(int argc, char **argv) {
    if (argc != 4)
        return 2;
    int v[3]{};
    for (int i = 0; i < 3; ++i) {
        std::string_view s = argv[i + 1];
        auto [p, e] = std::from_chars(s.data(), s.data() + s.size(), v[i]);
        if (e != std::errc{} || p != s.data() + s.size())
            return 2;
    }
    if (v[0] < 0 || v[0] > 2 || v[1] < 1 || v[2] < 1 || v[2] > 64)
        return 2;
    if (v[1] > (v[0] == 1 ? 10000 : v[0] == 2 ? 1000 : 108))
        return 2;
    verify(v[0], v[1], v[2]);
}
