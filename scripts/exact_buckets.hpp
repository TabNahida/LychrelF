#pragma once
// A set of 64-bit integers. A bijection spreads the high bits over
// buckets. The low 39 bits are all stored verbatim. Zero tags have
// their own ordered set so that no bit pattern acts as a false match.
#include <cstdint>
#include <memory>
#include <set>
#include <stdexcept>
#include <vector>
namespace lychrel {
class ExactBuckets {
    using Id = std::uint32_t;
    using U = std::uint64_t;
    static constexpr int H = 25, P = 64 - H, T = 16;
    static constexpr U mask = (U(1) << P) - 1;
    struct Bucket {
        unsigned char part[12][5]{};
        Id link = 0;
    };
    static_assert(sizeof(Bucket) == 64);
    std::vector<Id> top = std::vector<Id>(1u << H);
    std::vector<std::unique_ptr<Bucket[]>> store;
    std::set<U> zero;
    Id total = 0;

  public:
    // Both operations (xor by a right shift, odd multiplication) are
    // invertible on unsigned 64-bit words.
    bool put(U x) {
        U a = (x ^ (x >> 30)) * 0xbf58476d1ce4e5b9ULL;
        a = (a ^ (a >> 27)) * 0x94d049bb133111ebULL;
        a ^= a >> 31;
        U tail = a & mask;
        if (!tail)
            return zero.insert(x).second;
        auto p = &top[a >> P];
        while (*p) {
            auto &q = store[*p >> T][*p & ((1 << T) - 1)];
            for (auto &piece : q.part) {
                U u = U(piece[0]) | (U(piece[1]) << 8) | (U(piece[2]) << 16) | (U(piece[3]) << 24) |
                      (U(piece[4]) << 32);
                if (u == tail)
                    return false;
                if (!u) {
                    for (int j = 0; j < 5; j++)
                        piece[j] = tail >> (8 * j);
                    return true;
                }
            }
            p = &q.link;
        }
        if (total == UINT32_MAX)
            throw std::length_error("bucket capacity");
        ++total;
        Id hi = total >> T;
        if (hi == store.size())
            store.push_back(std::make_unique<Bucket[]>(1 << T));
        *p = total;
        auto &v = store[hi][total & ((1 << T) - 1)].part[0];
        for (int j = 0; j < 5; j++)
            v[j] = tail >> (8 * j);
        return true;
    }
};
} // namespace lychrel
