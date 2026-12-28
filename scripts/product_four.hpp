#pragma once
#include "return_cuts.hpp"
#include <unordered_set>

namespace lychrel::returns {
// Exhaustion check for the two product frontiers of 0101. Use it only
// after a large path-producing search stops on its work limit. A first
// intersection gives a distance but stores no predecessor tree.
struct ProductFour {
    using K = std::uint64_t;
    struct Layer {
        std::vector<K> q, old;
        std::unordered_set<K> keep;
        // Ordinary keys use at most 48 bits, and neither mask can be zero.
        std::vector<K> recent = std::vector<K>(1 << 22);
        size_t depth = 0;
        // Every retained key was seen on this side at no greater depth.
        // A collision can only allow extra visits. Pin entire layers every
        // 1024 levels to ensure that cycles eventually stop.
        void add(Key x) {
            K k = K(x);
            K h = (k ^ (k >> 20)) * 0x9e3779b97f4a7c15ULL;
            h ^= h >> 27;
            K &slot = recent[h & (recent.size() - 1)];
            if (slot == k)
                return;
            slot = k;
            if ((depth % 1024 == 0 || (h >> 57) == 0 || depth < 12) && !keep.insert(k).second)
                return;
            q.push_back(k);
        }
        void finish() {
            std::sort(q.begin(), q.end());
            q.erase(std::unique(q.begin(), q.end()), q.end());
        }
    };
    // Equal non-mask fields can have several products. Check each one
    // separately. Taking the union here would manufacture invalid paths.
    static bool intersect(const std::vector<K> &a, const std::vector<K> &b) {
        size_t i = 0, j = 0;
        while (i < a.size() && j < b.size()) {
            if ((a[i] >> 4) < (b[j] >> 4)) {
                ++i;
                continue;
            }
            if ((b[j] >> 4) < (a[i] >> 4)) {
                ++j;
                continue;
            }
            for (size_t k = j; k < b.size() && (a[i] >> 4) == (b[k] >> 4); k++)
                if (meet(a[i], b[k], 15))
                    return true;
            ++i;
        }
        return false;
    }
    size_t visits = 0;
    int run(int base, const std::vector<Key> &targets, size_t limit) {
        Inward in("0101");
        Outward out("0101");
        in.radix(base);
        out.radix(base);
        if (in.field > 20)
            throw std::invalid_argument("0101 cut width");
        visits = 1;
        Layer left, right;
        left.depth = 1;
        for (auto &e : in.edges(0, true, false))
            left.add(e.to);
        for (Key k : targets)
            right.add(k);
        left.finish();
        right.finish();
        // The first edge is constrained. After it, a shortest path has a
        // new singleton and a new reverse product at every split: an
        // earlier visit to either would give a shorter witness.
        while (!left.q.empty() && !right.q.empty()) {
            if (intersect(left.q, right.q))
                return int(left.depth + right.depth);
            bool forward = left.q.size() <= right.q.size();
            Layer &s = forward ? left : right;
            s.old.swap(s.q);
            s.q.clear();
            ++s.depth;
            visits += s.old.size();

            if (visits > limit)
                return -2;
            for (K k : s.old) {
                if (forward) {
                    for (auto &e : in.edges(k, false, false))
                        s.add(e.to);
                } else {
                    for (Key v : out.edges(k, false))
                        s.add(v);
                }
            }
            s.finish();
        }
        return -1;
    }
};
} // namespace lychrel::returns
