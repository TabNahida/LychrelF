#pragma once
// Complete layers in the individual-cut inverse and a forward search
// on the same cuts. A shortest path meets both current layers when
// their combined depth reaches its length.
#define main individual_four_main
#include "audit_period_four_pairs.cpp"
#undef main

namespace {
struct FourInverse : Engine {
    // One ordinary addition and one overflow. The sum q in the ordinary
    // row determines the next group's input as 2*q+delta. Every q in
    // [lo,hi] gives legal digits and the stated inner cut.
    struct Interval {
        int lo, hi, delta, initial;
        Key cut(int q) const { return initial + 16 * (q - lo); }
    };
    int options(Interval *out, int entry, bool first) const {
        const int c = entry & 1, r = (entry >> 1) & 1, e = (entry >> 2) & 1, a = (entry >> 3) - 1;
        int size = 0, n = b - 1;
        for (int f = int(first); f <= 1; ++f) {
            int y = a + f;
            if (y < 0 || y > n)
                continue;
            for (int h : {0, 1})
                for (int t : {0, 1})
                    for (int C : {0, 1}) {
                        // Ordinary digits q+c-b*t and q+h-b*r have sum s=2*q+d.
                        // The overflow has low digit s+e-b*C and offset s-b*f.
                        int d = c + h - b * (t + r);
                        int lo = std::max({0, b * t - c, b * r - h + int(first)});
                        int hi = std::min({2 * n, b * t - c + n, b * r - h + n});
                        int min_s = std::max({0, b * C - e, b * f - 1});
                        int max_s = std::min({2 * n, b * C - e + n, b * f + n});
                        if (lo > hi || 2 * hi + d < min_s || 2 * lo + d > max_s)
                            continue;
                        lo = std::max(lo, (min_s - d + 1) / 2);
                        hi = std::min(hi, (max_s - d) / 2);
                        if (lo <= hi)
                            out[size++] = {lo, hi, d + e - b * C + y,
                                           int(pack(t, h, C, 2 * lo + d - b * f))};
                    }
        }
        return size;
    }

    Seen front;
    std::vector<Key> outer;
    template <class Submit> void emit(Key k, bool first, Submit submit) const {
        Interval x[16], y[16];
        int nx = options(x, k & 0xffffff, first), ny = options(y, k >> 24, first);
        for (int i = 0; i < nx; i++)
            for (int j = 0; j < ny; j++) {
                auto &a = x[i], &d = y[j];
                int v = -2 * a.delta - d.delta;
                if (v % 3)
                    continue;
                int q = v / 3, z = 2 * q + a.delta;
                if (q < a.lo || q > a.hi || z < d.lo || z > d.hi)
                    continue;
                Key t = a.cut(q) | (d.cut(z) << 24);
                submit(t);
            }
    }
    void forward(Key k, bool first) {
        emit(k, first, [&](Key t) {
            if (front.take(t))
                next.push_back(t);
        });
    }
    size_t work;
    int solve(int base, const std::vector<Key> &targets, size_t limit) {
        b = base;
        seen.clear();
        level.clear();
        work = 0;
        for (Key t : targets)
            if (seen.take(t))
                level.push_back(t);
        int depth = 0;
        bool first = true;
        front.clear();
        outer.assign(1, 8 + (Key(8) << 24));
        while (!level.empty() && !outer.empty()) {
            ++depth;
            next.clear();
            // Keep small searches (including the previous census) inverse-only.
            // Expanding a whole layer in either direction preserves
            // the shortest distance. In the upper range a skewed
            // frontier can make the cumulative count misleading.
            bool reverse = b <= 100001 || seen.count < 500000 ||
                           (b <= 250001 ? seen.count <= 3 * front.count
                                        : !first && level.size() <= outer.size());
            if (reverse) {
                for (Key k : level) {
                    if (expand(k)) {
                        if (!first)
                            throw std::logic_error("missed intersection");
                        work = seen.count;
                        return depth;
                    }
                    if (seen.count + front.count > limit) {
                        work = seen.count + front.count;
                        return -2;
                    }
                }
            } else {
                for (Key k : outer) {
                    forward(k, first);
                    if (seen.count + front.count > limit) {
                        work = seen.count + front.count;
                        return -2;
                    }
                }
                if (first)
                    std::sort(level.begin(), level.end());
                first = false;
            }
            work = seen.count + front.count;
            if (!first) {
                auto &other = reverse ? outer : level;
                std::sort(next.begin(), next.end());
                auto a = next.begin(), d = other.begin();
                while (a != next.end() && d != other.end()) {
                    if (*a == *d)
                        return depth;
                    if (*a < *d)
                        ++a;
                    else
                        ++d;
                }
            }
            next.swap(reverse ? level : outer);
        }
        return -1;
    }
};
} // namespace
