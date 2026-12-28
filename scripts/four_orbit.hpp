#pragma once
#include "four_inverse.hpp"

// Shortest distances for two ordinary/overflow groups in a larger radix.
// The first forward edge has the leading-digit constraint. Only the graph
// after that edge is quotiented. Swapping the two groups is a time rotation.
// Complementing every digit is allowed when it preserves the target set
// up to rotation. Both operations commute with all interior transitions.
namespace {
struct OrbitFour : FourInverse {
  private:
    static constexpr Key mask = (Key(1) << 24) - 1;
    bool both = false;
    Key canonical(Key x) const {
        Key l = x & mask, r = x >> 24;
        Key a = std::min(l, r), d = std::max(l, r);
        // Complement sends a bit to 1-bit and the offset z to b-2-z.
        const Key t = 8 * b + 7;
        if (both && a + d > t)
            return ((t - d) << 24) | (t - a);
        return (a << 24) | d;
    }
    bool closed(const std::vector<Key> &targets) const {
        Key t = 8 * b + 7;
        Key base = t | (t << 24);
        for (Key x : targets) {
            Key c = base - x;
            Key r = ((c & mask) << 24) | (c >> 24);
            if (std::find(targets.begin(), targets.end(), c) == targets.end() &&
                std::find(targets.begin(), targets.end(), r) == targets.end())
                return false;
        }
        return true;
    }

    struct Layer {
        std::vector<Key> q, old;
        Seen keep;
        int depth = 0;
        void reset() {
            q.clear();
            old.clear();
            keep.clear();
            depth = 0;
        }
    } left, right;

    // Each retained entry is a full key and a job id, never a fingerprint.
    // Eviction can only add redundant visits. Persistent layers stop cycles.
    static constexpr int bits = 22;
    std::vector<Key> cache;
    uint16_t epoch = 0;
    void add(Key x, Layer &layer) {
        Key k = canonical(x);
        Key h = (k ^ (k >> 19)) * 0xd6e8feb86659fd93ULL;
        h ^= h >> 28;
        Key &slot = cache[2 * (h & ((1ULL << (bits - 1)) - 1)) + (&layer == &left)];
        Key entry = k | (Key(epoch) << 48);
        if (slot == entry)
            return;
        slot = entry;
        if ((layer.depth % 512 == 0 || h >> 58 == 0 || layer.depth < 30) && !layer.keep.take(k))
            return;
        layer.q.push_back(k);
    }

    void inverse(Key key) {
        invert(0, key & mask);
        invert(1, key >> 24);
        for (const auto &a : choice[0])
            for (const auto &d : choice[1]) {
                for (int k = 0; k < 4; k++) {
                    int c = k & 1, e = k >> 1;
                    int x = a.low_start + c, y = d.input - x;
                    int r = d.low_start + e, s = a.input - r;
                    if (std::min({x, y, r, s}) < 0 || std::max({x, y, r, s}) >= b)
                        continue;
                    Key t = (a.bits + 4 * c + 8 * (y - a.f + 1)) |
                            (Key(d.bits + 4 * e + 8 * (s - d.f + 1)) << 24);
                    add(t, right);
                }
            }
    }

    int distance(int base, const std::vector<Key> &targets, size_t limit) {
        b = base;
        work = 0;
        both = closed(targets);
        if (++epoch == 0 || cache.empty()) {
            cache.assign(1ULL << bits, 0);
            epoch = 1;
        }
        left.reset();
        right.reset();
        left.q.push_back(8 + (Key(8) << 24));
        for (Key k : targets)
            add(k, right);
        std::sort(right.q.begin(), right.q.end());
        while (!left.q.empty() && !right.q.empty()) {
            bool rev = left.depth && left.q.size() > right.q.size();
            Layer &s = rev ? right : left;
            auto &other = (rev ? left : right).q;
            ++s.depth;
            s.q.swap(s.old);
            s.q.clear();
            work += s.old.size();
            if (work > limit)
                return -2;
            if (rev) {
                for (Key k : s.old)
                    inverse(k);
            } else {
                for (Key k : s.old)
                    emit(k, s.depth == 1, [&](Key t) { add(t, left); });
            }
            std::sort(s.q.begin(), s.q.end());
            s.q.erase(std::unique(s.q.begin(), s.q.end()), s.q.end());
            auto a = s.q.begin(), o = other.begin();
            while (a != s.q.end() && o != other.end()) {
                if (*a == *o)
                    return left.depth + right.depth;
                if (*a < *o)
                    ++a;
                else
                    ++o;
            }
        }
        return -1;
    }

  public:
    int solve(int base, const std::vector<Key> &targets, size_t limit) {
        if (base <= 500001)
            return FourInverse::solve(base, targets, limit);
        // A small negative reverse tree is usually cheaper to finish as is.
        constexpr size_t split = 100000;
        int first = FourInverse::solve(base, targets, std::min(split, limit));
        if (first != -2 || work >= limit)
            return first;
        size_t done = work;
        int answer = distance(base, targets, limit - done);
        work += done;
        return answer;
    }
};
} // namespace
