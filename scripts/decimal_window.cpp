// Construct a lower-bound forest for the time of a decimal palindrome visit.
// The verifier is a separate executable with no code shared with this file.
#include <algorithm>
#include "decimal_image.hpp"
#include <charconv>
#include <cstdint>
#include <cstdio>
#include <cstring>
#include <iostream>
#include <stdexcept>
#include <string_view>
#include <utility>
#include <vector>

namespace {
using namespace decimal;
constexpr Index branch_tag = 224;

// A score fits in one byte. A larger tag indexes a tiny array containing
// only the children that actually branched. Its allocation doubles on demand.
struct Handle {
    Index row, slot;
};
struct Row {
    Index offset = 0;
    std::uint8_t label[radix]{}, minimum = 0;
};

class Forest {
    Index limit;
    std::vector<Row> rows;
    std::vector<Index> pool;
    Index spare[radix + 1]{};
    std::vector<std::uint8_t> buffer;
    std::uint64_t probes = 0;
    Index allocate(Index size) {
        if (spare[size]) {
            Index offset = spare[size];
            spare[size] = pool[offset];
            return offset;
        }
        Index offset = pool.size();
        if (offset + size > 2 * limit + 100)
            throw std::length_error("child pool exhausted");
        pool.resize(offset + size);
        return offset;
    }

    Index tag(Handle i) const { return rows[i.row].label[i.slot]; }
    bool branch(Handle i) const { return tag(i) >= branch_tag; }
    Index child(Handle i) const { return pool[rows[i.row].offset + tag(i) - branch_tag]; }
    Index score(Handle i) const { return branch(i) ? rows[child(i)].minimum : tag(i); }

    void split(Handle i, int k) {
        if (branch(i))
            return;
        if (k == depth_limit || rows.size() >= limit)
            throw std::length_error("depth or row limit reached without a certificate");
        auto &row = rows[i.row];
        Index count = 0;
        for (auto t : row.label)
            count += t >= branch_tag;
        if (!(count & (count - 1))) {
            Index next = allocate(std::clamp(2 * count, 1u, Index(radix)));
            if (count) {
                std::copy_n(pool.begin() + row.offset, count, pool.begin() + next);
                pool[row.offset] = spare[count];
                spare[count] = row.offset;
            }
            row.offset = next;
        }
        Index index = rows.size();
        pool[row.offset + count] = index;
        // Capacity is reserved in advance. All references remain valid.
        auto &new_row = rows.emplace_back();
        new_row.minimum = tag(i);
        std::memset(new_row.label, new_row.minimum, radix);
        row.label[i.slot] = branch_tag + count;
        if (index % 5000000 == 0)
            std::cerr << index << " rows, " << probes << " demands\n";
    }

    std::pair<Handle, int> find(Word z, int k, Index r) const {
        Handle i{0, r};
        int n = 0;
        while (n < k && branch(i)) {
            i = {child(i), Index(z) & 31};
            ++n;
            z >>= 5;
        }
        return {i, n};
    }

    // Demand a bound of at least t for r visits. Time decreases across each
    // transition. A failed demand splits the shallowest implicated leaves.
    // A changed destination shorter than the source calls for a fresh lookup.
    bool prove(Handle i, Word q, int k, Index r, int t, int shortest, int source) {
        if (t <= int(score(i)))
            return true;
        if (!r) {
            if (shortest >= depth_limit)
                throw std::length_error("depth limit reached without a certificate");
            return false;
        }
        ++probes;
        if (!branch(i)) {
            bool ok = true;
            for (int bit = 0; bit < 2 && !branch(i); ++bit) {
                auto [z, match] = image(q, k, bit);
                auto [j, depth] = find(z, k, r - match);
                if (prove(j, z & (31 * masks[depth]), depth, r - match, t - 1,
                          std::min(k, shortest), k))
                    continue;
                if (branch(j) && depth < k && depth < shortest) {
                    --bit;
                    continue;
                }
                ok = false;
                break;
            }
            if (ok && !branch(i)) {
                rows[i.row].label[i.slot] = t;
                return true;
            }
            if (!ok) {
                if (k <= shortest)
                    split(i, k);
                if (k >= shortest)
                    return false;
            }
        }
        if (k < source)
            return false;
        Index u = child(i);
        for (Index x = !k; x < radix; ++x)
            if (!prove({u, x}, q + (Word(x) << (5 * k)), k + 1, r, t, shortest, 0))
                return false;
        rows[u].minimum = t;
        return true;
    }

    void flush() {
        if (std::fwrite(buffer.data(), 1, buffer.size(), stdout) != buffer.size())
            throw std::runtime_error("write error");
        buffer.clear();
    }
    void emit(Handle i, int k) {
        buffer.push_back(branch(i) ? 255 : tag(i));
        if (buffer.size() >= 1048576)
            flush();
        if (branch(i)) {
            Index u = child(i);
            for (Index x = !k; x < radix; ++x)
                emit({u, x}, k + 1);
        }
    }

public:
    explicit Forest(Index maximum) : limit(maximum) {
        rows.reserve(limit);
        pool.reserve(2 * limit + 100);
        pool.push_back(0);
        rows.resize(1); // slot zero is always d(q,0) = 0
    }

    void run(Index levels, int target) {
        // The early times are additional goals to certify, never assumptions.
        constexpr int lower[] = {0, 1, 2, 3, 4, 6, 8, 10, 11, 12, 16, 18, 53};
        for (Index i = 1; i <= levels; ++i)
            split({0, i}, 0);
        for (Index i = levels; i; --i)
            if (!prove({0, i}, 0, 0, i, i == levels ? target : lower[i], depth_limit, 0))
                throw std::runtime_error("unresolved demand");
        for (Index i = 1; i <= levels; ++i)
            emit({0, i}, 0);
        flush();
        if (std::fflush(stdout))
            throw std::runtime_error("flush error");
        std::cerr << rows.size() - 1 << " branches, " << probes << " demands\n";
    }
};

Index argument(std::string_view s, Index upper) {
    Index n;
    auto [end, error] = std::from_chars(s.begin(), s.end(), n);
    if (error != std::errc{} || end != s.end() || n < 1 || n > upper)
        throw std::invalid_argument("argument out of range");
    return n;
}
} // namespace

int main(int argc, char **argv) try {
    if (argc != 4)
        throw std::invalid_argument("usage: decimal_window VISITS MINIMUM MAX_ROWS > certificate.bin");
    Index r = argument(argv[1], 13), t = argument(argv[2], branch_tag - 1);
    Forest(argument(argv[3], 1000000000)).run(r, t);
} catch (const std::exception &error) {
    std::cerr << error.what() << '\n';
    return 1;
}
