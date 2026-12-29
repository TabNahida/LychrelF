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
// The fast path fits 25 sums in a single word. The second lane is only
// touched by the deep leaves of the palindrome-start forest. Keep the
// depth within the independent reader's 128-bit decimal arithmetic.
constexpr int deep = 37;
static_assert((deep - depth_limit) * 5 < 64);
struct Prefix {
    Word first;
    std::uint64_t extra;
    Prefix(Word a = 0, std::uint64_t b = 0) : first(a), extra(b) {}
    int get(int i) const {
        return i < depth_limit ? (first >> (5 * i)) & 31 : (extra >> (5 * (i - depth_limit))) & 31;
    }
    Prefix push(int k, int x) const {
        if (k < depth_limit)
            return {first + (Word(x) << (5 * k))};
        return {first, extra + (std::uint64_t(x) << (5 * (k - depth_limit)))};
    }
    Prefix trim(int k) const {
        if (k < depth_limit)
            return {first & (31 * masks[k])};
        return {first, extra & ((std::uint64_t(1) << (5 * (k - depth_limit))) - 1)};
    }
};
struct Step {
    Prefix sums;
    bool match;
};

Step full_image(Prefix q, int k, int bit) {
    int high[deep + 1];
    for (int i = k - 1; i >= 0; i--) {
        int x = q.get(i) + bit;
        high[i + 1] = x % 10;
        bit = x / 10;
    }
    high[0] = bit;
    Prefix z;
    bool match = true;
    int carry = 0;
    for (int i = 0; i < k; i++) {
        int x = q.get(i) + carry;
        carry = x / 10;
        x %= 10;
        int y = high[i + 1 - bit];
        match &= x == y;
        z = z.push(i, x + y);
    }
    return {z, match};
}
Step add(Prefix q, int k, int bit) {
    if (k > depth_limit)
        return full_image(q, k, bit);
    auto [z, h] = image(q.first, k, bit);
    return {Prefix(z), h};
}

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
        if (k == deep || rows.size() >= limit)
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

    std::pair<Handle, int> find(Prefix z, int k, Index r) const {
        Handle i{0, r};
        int n = 0;
        while (n < k && branch(i)) {
            i = {child(i), Index(z.get(n))};
            ++n;
        }
        return {i, n};
    }

    // Demand a bound of at least t for r visits. Time decreases across each
    // transition. A failed demand splits the shallowest implicated leaves.
    // A changed destination shorter than the source calls for a fresh lookup.
    bool prove(Handle i, Prefix q, int k, Index r, int t, int shortest, int source,
               bool even = false) {
        if (t <= int(score(i)))
            return true;
        if (!r) {
            if (shortest >= deep)
                throw std::length_error("depth limit reached without a certificate");
            return false;
        }
        ++probes;
        if (!branch(i)) {
            bool ok = true;
            for (int bit = 0; bit < 2 && !branch(i); ++bit) {
                auto [z, match] = add(q, k, bit);
                auto [j, depth] = find(z, k, r - match);
                if (prove(j, z.trim(depth), depth, r - match, t - 1, std::min(k, shortest), k))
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
        // Restrict only the starting prefix. Subsequent steps can have
        // odd sums. Partial coverage cannot raise the subtree minimum.
        const Index step = even ? 2 : 1;
        for (Index x = k ? 0 : step; x < radix; x += step)
            if (!prove({u, x}, q.push(k, x), k + 1, r, t, shortest, 0, even))
                return false;
        if (!even)
            rows[u].minimum = t;
        return true;
    }

    // Rebuild the compact child arrays from a previous preorder export.
    // Leaf labels are starting guesses. A new export must still be checked
    // from the first leaf to the last by the independent readers.
    unsigned char old_byte() {
        if (cursor == chunk.size()) {
            cursor = 0;
            chunk.resize(1 << 20);
            auto n = std::fread(chunk.data(), 1, chunk.size(), stdin);
            if (!n)
                throw std::runtime_error("incomplete starting forest");
            chunk.resize(n);
        }
        return chunk[cursor++];
    }
    std::vector<unsigned char> chunk;
    std::size_t cursor = 0;

    void load(Handle i, int k) {
        const auto label = old_byte();
        if (label != 255) {
            if (!k || label >= branch_tag)
                throw std::runtime_error("invalid starting forest label");
            rows[i.row].label[i.slot] = label;
            return;
        }
        split(i, k);
        auto r = child(i);
        Index minimum = branch_tag;
        for (Index x = !k; x < radix; ++x) {
            load({r, x}, k + 1);
            minimum = std::min(minimum, score({r, x}));
        }
        rows[r].minimum = minimum;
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

    void run(Index levels, int target, bool even, bool extend) {
        // The early times are additional goals to certify, never assumptions.
        constexpr int lower[] = {0, 1, 2, 3, 4, 6, 8, 10, 11, 12, 16, 18, 53};
        for (Index i = 1; i <= levels; ++i) {
            if (extend) {
                load({0, i}, 0);
                continue;
            }
            // One addition can give at most one visit.
            if (even)
                rows[0].label[i] = i;
            split({0, i}, 0);
        }
        if (extend && (cursor != chunk.size() || std::fgetc(stdin) != EOF || std::ferror(stdin)))
            throw std::runtime_error("trailing data or input error");
        if (even && !prove({0, levels}, 0, 0, levels, target, deep, 0, true))
            throw std::runtime_error("unresolved palindrome-start demand");
        for (Index i = levels; i; --i)
            if (!prove({0, i}, 0, 0, i, i == levels && !even ? target : lower[i], deep, 0))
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
    bool even = argc >= 5 && std::string_view(argv[4]) == "even";
    bool extend = even && argc == 6 && std::string_view(argv[5]) == "--extend";
    if (argc != 4 && !(argc == 5 && even) && !extend)
        throw std::invalid_argument("usage: decimal_window VISITS MINIMUM MAX_ROWS [even [--extend "
                                    "< previous.bin]] > certificate.bin");
    Index r = argument(argv[1], even ? 12 : 13), t = argument(argv[2], branch_tag - 1);
    Forest(argument(argv[3], 1000000000)).run(r, t, even, extend);
} catch (const std::exception &error) {
    std::cerr << error.what() << '\n';
    return 1;
}
