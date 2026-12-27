// Exact search for a palindrome strictly between x and its first
// single-digit shift b*x. The last addition is the only overflow.
// Earlier carry codes have their first bit at the high end.
#include <algorithm>
#include <charconv>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <limits>
#include <string_view>
#include <unordered_map>
#include <vector>
#include <omp.h>

namespace {
using Count = std::uint64_t;
struct Cut {
    int high, low, up, down, out, in;
    bool operator==(const Cut &) const = default;
    Cut reflect() const { return {low, high, down, up, in, out}; }
};
struct Hash {
    std::size_t operator()(Cut k) const {
        Count h = (Count(k.high) * 1000003 + k.low) * 2 + k.out;
        return ((h * 524309 + k.up) * 524309 + k.down) * 2 + k.in;
    }
};
struct Node {
    Cut cut;
    int depth, parent;
};
constexpr Cut start{1, 0, 0, 0, 1, 0};
constexpr int large = 65536;
constexpr int infinity = std::numeric_limits<int>::max();

struct Search {
    int b = 0, r = 0, block = 0;
    std::vector<Node> queue;
    std::unordered_map<Cut, int, Hash> index;
    std::vector<int> answer;
    int best;
    Count checked;
    bool tree;

    void found(int i, bool odd) {
        int width = 2 * queue[i].depth + int(odd);
        if (width >= best)
            return;
        best = width;
        answer.resize(width);
        if (odd)
            answer[width / 2] = queue[i].cut.high;
        while (i) {
            auto &v = queue[i];
            answer[v.depth - 1] = queue[v.parent].cut.high;
            answer[width - v.depth] = v.cut.low;
            i = v.parent;
        }
    }
    void visit(int i) {
        ++checked;
        const auto [s, d, parent] = queue[i];
        if (2 * d >= best)
            return;
        if (s == s.reflect()) {
            found(i, false);
            return;
        }
        if (2 * d + 1 >= best)
            return;
        // Undo the final addition, then the r width-preserving additions.
        for (int carry = 0; carry < 2; ++carry) {
            int y = s.low - s.in + b * carry;
            if (y < 0 || y > 2 * b - 2)
                continue;
            for (int u = 0; u < 2; ++u) {
                int h = y + u - b * s.out;
                if (0 <= h && h < b)
                    previous(i, s, {h, 0, 0, 0, u, carry}, 0, y);
            }
        }
    }
    void previous(int i, Cut s, Cut z, int bit, int y) {
        if (bit == r) {
            z.low = y - s.high;
            if (z.low >= 0 && z.low < b)
                accept(i, s, z);
            return;
        }
        // 2*S + nextHigh + lowIn = y + b*(highOut + nextLow).
        // Trying nextLow fixes both S and nextHigh by division by two.
        const int highOut = (s.up >> bit) & 1, lowIn = (s.down >> bit) & 1;
        for (int v = 0; v < 2; ++v) {
            int total = y + b * (highOut + v) - lowIn;
            if (total < 0)
                continue;
            int sum = total / 2, u = total % 2;
            if ((block >> bit) & (u | v))
                continue;
            if (unsigned(sum + u - b * highOut) >= unsigned(b) ||
                unsigned(sum + lowIn - b * v) >= unsigned(b))
                continue;
            auto w = z;
            w.up |= u << bit;
            w.down |= v << bit;
            previous(i, s, w, bit + 1, sum);
        }
    }
    void accept(int i, Cut s, Cut z) {
        if (z == s.reflect()) {
            found(i, true);
            return;
        }
        int depth = queue[i].depth + 1;
        if (2 * depth >= best)
            return;
        if (tree) {
            // For the few very wide layers, walk all simple paths instead
            // of retaining the frontier. A repeated cut can be deleted.
            for (const auto &a : queue)
                if (a.cut == z)
                    return;
            if (depth > 256) {
                std::cerr << "unresolved path at base " << b << '\n';
                std::exit(1);
            }
            queue.push_back({z, depth, i});
            visit(i + 1);
            queue.pop_back();
        } else if (index.emplace(z, int(queue.size())).second) {
            queue.push_back({z, depth, i});
        }
    }
    void solve(int base, int r0, int bit) {
        b = base;
        r = r0;
        block = bit;
        best = infinity;
        checked = 0;
        tree = false;
        answer.clear();
        // The second cut has high code b mod 2^r. This digit of the
        // code must be zero for the selected no-carry addition.
        if (b & block)
            return;
        index.clear();
        queue.clear();
        queue.push_back({start, 0, -1});
        index.emplace(start, 0);
        for (int i = 0; i < int(queue.size()); ++i) {
            if (2 * queue[i].depth >= best)
                break;
            if (queue.size() > large) {
                queue.resize(1);
                tree = true;
                visit(0);
                return;
            }
            visit(i);
        }
    }
};
void run(int first, int last, int threads) {
    Count jobs = 0, visits = 0, restarts = 0;
    int positives = 0;
#pragma omp parallel num_threads(threads) reduction(+ : jobs, visits, restarts, positives)
    {
        Search search;
#pragma omp for schedule(dynamic, 256)
        for (int b = first; b <= last; ++b) {
            for (int r = 1; (1 << r) <= b; ++r) {
                if ((2 << r) == b)
                    continue; // exactly the palindromic starts
                for (int t = 1; t <= r; ++t) {
                    ++jobs;
                    search.solve(b, r, 1 << (r - t));
                    visits += search.checked;
                    restarts += search.tree;
                    if (search.answer.empty())
                        continue;
                    ++positives;
#pragma omp critical
                    {
                        std::cout << "S " << b << ' ' << r + 1 << ' ' << t << ' ' << search.best;
                        for (int v : search.answer)
                            std::cout << ' ' << v;
                        std::cout << '\n';
                    }
                }
            }
        }
    }
    std::cout << "Z " << jobs << ' ' << positives << ' ' << visits << ' ' << restarts << '\n';
}
} // namespace

int main(int argc, char **argv) {
    if (argc != 4)
        return 2;
    int x[3]{};
    for (int i = 0; i < 3; ++i) {
        std::string_view s = argv[i + 1];
        auto [p, e] = std::from_chars(s.data(), s.data() + s.size(), x[i]);
        if (e != std::errc{} || p != s.data() + s.size())
            return 2;
    }
    if (x[0] < 3 || x[0] > x[1] || x[1] > 1000000 || x[2] < 1 || x[2] > 64)
        return 2;
    run(x[0], x[1], x[2]);
}
