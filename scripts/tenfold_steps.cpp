// Prove a finite avoidance horizon for every word in the two-step
// decimal shift language, without imposing a maximum input length.
// Each node describes outside pairs. Check its two possible centers,
// then extend the runs or certify every continuation simultaneously.
#include <algorithm>
#include <bit>
#include <charconv>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <iostream>
#include <string_view>
#include <vector>
#include <omp.h>

namespace {
using Digit = std::uint8_t;
using Word = std::vector<Digit>;
using U = std::uint64_t;
constexpr Digit high[] = {1, 1, 3, 5, 0, 4, 5}, low[] = {4, 5, 9, 4, 6, 8, 8};

// Eight independent byte sums are at most 18. A bias of 246 makes
// carry out of each byte exactly the decimal carry. Nonoverflowing
// bytes retain the bias and can be identified by their high bits.
U flip(U x) {
    x = ((x >> 8) & 0x00ff00ff00ff00ffULL) | ((x & 0x00ff00ff00ff00ffULL) << 8);
    x = ((x >> 16) & 0x0000ffff0000ffffULL) | ((x & 0x0000ffff0000ffffULL) << 16);
    return (x >> 32) | (x << 32);
}
int step(const Digit *x, Digit *y, int n) {
    int i = 0;
    unsigned carry = 0;
    for (; i + 8 <= n; i += 8) {
        U a, b;
        std::memcpy(&a, x + i, 8);
        std::memcpy(&b, x + n - i - 8, 8);
        if constexpr (std::endian::native == std::endian::big)
            a = flip(a);
        else
            b = flip(b);
        U raw = a + b + carry;
        U biased = raw + 0xf6f6f6f6f6f6f6f6ULL;
        carry = biased < raw;
        U out = biased - ((biased & 0x8080808080808080ULL) >> 7) * 246;
        if constexpr (std::endian::native == std::endian::big)
            out = flip(out);
        std::memcpy(y + i, &out, 8);
    }
    for (; i < n; i++) {
        unsigned a = x[i] + x[n - 1 - i] + carry;
        carry = a >= 10;
        y[i] = a - carry * 10;
    }
    if (carry)
        y[n++] = 1;
    return n;
}

struct Cell {
    int length = 0;
    Digit first = 0, pendingLow = 0, lowCarry = 0;
    // 0 while growth is undetermined, 1 for same width, 2 for growth.
    Digit phase = 0;
    bool unequal = false;
};

struct Prefix {
    std::vector<Cell> row;
    int remaining;
    Word left, right;
    explicit Prefix(int time) : row(time + 1), remaining(time + 1) {}

    // Emit settled pairs to the next iteration. A run of sums equal
    // to nine relays the unknown high carry. The next non-nine sum
    // settles that run and the preceding non-nine digit together.
    void feed(unsigned t, unsigned a, unsigned b) {
        auto &v = row[t];
        if (a != b && !v.unequal) {
            v.unequal = true;
            --remaining;
        }
        if (t + 1 == row.size())
            return;
        unsigned sum = a + b;
        if (sum == 9) {
            ++v.length;
            return;
        }
        unsigned carry = sum > 9;
        unsigned pad = carry ? 0 : 9, lowPad = v.lowCarry ? 0 : 9;
        unsigned lo = sum + v.lowCarry - 10 * carry;
        if (v.phase == 0) {
            if (carry)
                feed(t + 1, 1, v.length ? 9 : lo);
            for (int j = 0; j < v.length; ++j)
                feed(t + 1, pad, carry && j + 1 == v.length ? lo : 9);
            v.phase = 1 + carry;
        } else if (v.phase == 1) {
            feed(t + 1, v.first + carry, v.pendingLow);
            for (int j = 1; j < v.length; ++j)
                feed(t + 1, pad, lowPad);
        } else {
            feed(t + 1, v.first + carry, v.length > 1 ? lowPad : lo);
            for (int j = 1; j < v.length; ++j)
                feed(t + 1, pad, j + 1 == v.length ? lo : lowPad);
        }
        v.length = 1;
        v.first = sum % 10;
        v.pendingLow = lo;
        v.lowCarry = carry;
    }
    void append(Digit h, Digit l) {
        left.push_back(h);
        right.push_back(l);
        feed(0, h, l);
    }
    void block(bool odd) {
        for (int j = 0; j < 7; ++j)
            append(odd ? high[j] : low[6 - j], odd ? low[j] : high[6 - j]);
    }
    int depth() const { return static_cast<int>(left.size()); }
};

struct Totals {
    U finite = 0, leaves = 0, lengths = 0, widths = 0;
    int depth = 0;
    void join(const Totals &y) {
        finite += y.finite;
        leaves += y.leaves;
        lengths += y.lengths;
        widths += y.widths;
        depth = std::max(depth, y.depth);
    }
};

[[noreturn]] void stop(const char *msg, const Prefix &p, int c, int t) {
    std::cerr << msg << " at step " << t << " on ";
    for (auto h : p.left)
        std::cerr << int(h);
    if (c >= 0)
        std::cerr << c;
    for (auto it = p.right.rbegin(); it != p.right.rend(); ++it)
        std::cerr << int(*it);
    std::cerr << "\n";
    std::exit(1);
}
struct Job {
    Prefix prefix;
    int block;
    // A positive budget stops a single long run so that its closed
    // words can be split across workers. Zero permits any length.
    int budget = 0;
};

struct Engine {
    int time, blocks;
    Word x, y;
    Totals total;
    Engine(int time, int blocks) : time(time), blocks(blocks) {}
    void center(const Prefix &p, int c) {
        int d = p.depth(), n = 2 * d + (c >= 0);
        x.resize(n + time + 1);
        y.resize(n + time + 1);
        std::copy(p.right.begin(), p.right.end(), x.begin());
        if (c >= 0)
            x[d] = c;
        std::reverse_copy(p.left.begin(), p.left.end(), x.begin() + n - d);
        ++total.finite;
        total.lengths += n;
        for (int t = 0; t <= time; t++) {
            if (std::equal(x.begin(), x.begin() + n / 2, x.rbegin() + (x.size() - n)))
                stop("palindrome", p, c, t);
            if (t == time)
                break;
            n = step(x.data(), y.data(), n);
            x.swap(y);
        }
        total.widths += n;
    }
    bool exit(const Prefix &p) {
        total.depth = std::max(total.depth, p.depth());
        if (!p.remaining) {
            ++total.leaves;
            return true;
        }
        // A failure to settle a prefix is never an exclusion.
        if (p.depth() > 4 * time + 64)
            stop("unresolved", p, -1, time);
        return false;
    }
    void visit(Prefix &p, int block, int budget, std::vector<Job> *jobs) {
        bool odd = block % 2;
        for (int used = 0; !budget || used < budget; ++used) {
            if (jobs && ((blocks == 0 && p.depth() >= 30) || (blocks == 2 && block == 2))) {
                jobs->push_back({p, block});
                return;
            }
            if (exit(p))
                return;
            int z = odd ? 9 : 0;
            center(p, -1);
            center(p, z);
            if (!blocks || block < blocks) {
                Prefix next = p;
                next.block(!odd);
                visit(next, block + 1, 0, jobs);
            }
            p.append(z, z);
        }
    }
};
void verify(int time, int blocks, int threads) {
    Prefix root(time);
    root.block(true);
    std::vector<Job> jobs;
    Engine first(time, blocks);
    if (blocks == 1) {
        while (!first.exit(root)) {
            // Split the one-parameter family into disjoint finite ranges.
            jobs.push_back({root, 1, 0});
            auto &j = jobs.back();
            while (j.budget < 64 && root.remaining) {
                root.append(9, 9);
                ++j.budget;
            }
        }
    } else
        first.visit(root, 1, 0, &jobs);
    auto &out = first.total;
#pragma omp parallel num_threads(threads)
    {
        Engine run(time, blocks);
#pragma omp for schedule(dynamic, 1)
        for (std::size_t i = 0; i < jobs.size(); ++i) {
            auto &j = jobs[i];
            run.visit(j.prefix, j.block, j.budget, nullptr);
        }
#pragma omp critical
        out.join(run.total);
    }
    std::cout << blocks << " " << time << " " << out.finite << " " << out.leaves << " " << out.depth
              << " " << out.lengths << " " << out.widths << "\n";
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
    verify(v[1], v[0], v[2]);
}
