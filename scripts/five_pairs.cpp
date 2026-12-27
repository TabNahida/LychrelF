// Exact longest tight streak in a Mersenne base. Emit both a path and a
// refutation table. The verifier does not need to reproduce this search.
#include <algorithm>
#include <array>
#include <bit>
#include <cstdint>
#include <iostream>
#include <limits>
#include <stdexcept>
#include <string>
#include <unordered_map>
#include <utility>
#include <vector>

namespace {
using Node = std::uint64_t;
using Frame = std::array<unsigned, 7>;

struct Record {
    unsigned possible = 0;
    unsigned impossible = 0;
};

class Search {
    const unsigned b, width, radix, depth;
    std::array<std::unordered_map<Node, Record>, 8> table;
    std::vector<unsigned> path;

    Frame decode(Node u, unsigned d) const {
        Frame x{};
        while (d) {
            x[--d] = u % radix;
            u /= radix;
        }
        return x;
    }

    // With a later tight gap still needed, the sum right after growth
    // cannot exceed 3. Work backwards through t -> 2t or 2t+1.
    bool fits(unsigned s, unsigned left) const {
        return (left && (b >> (left - 1)) == s) || ((b + 1) >> left) == s ||
               ((b + 2) >> left) == s || (b == 3 && ((b - 1) >> left) == s);
    }

    bool allowed(Node u, unsigned d, unsigned n, bool trace = false) {
        if (!n)
            return true;
        // Every solution projects to one on all shorter prefixes.
        if (d > 1 && !allowed(u / radix, d - 1, n))
            return false;
        auto &row = table[d][u];
        if (row.impossible && row.impossible <= n)
            return false;
        if (row.possible >= n && !trace)
            return true;
        const Frame x = decode(u, d);
        if (x[0] > 3) {
            row.impossible = 1;
            return false;
        }
        const unsigned goal = width - (x[0] > 1);
        auto visit = [&](auto &&self, const Frame &s, unsigned t, unsigned word) -> bool {
            if (n > 1 && !fits(s[0], goal - t))
                return false;
            for (unsigned inside : {0u, 1u}) {
                Frame a{};
                unsigned carry = inside;
                for (unsigned j = d; j > 0; --j) {
                    const auto v = s[j - 1] + carry;
                    carry = v >= b;
                    a[j - 1] = v - b * carry;
                }
                const unsigned bits = 2 * word + inside;
                if (!carry) {
                    if (t == goal)
                        continue;
                    unsigned lo = 0;
                    for (unsigned j = 0; j < d; ++j) {
                        const auto q = s[j] + lo;
                        lo = q >= b;
                        a[j] += q - b * lo;
                    }
                    if (self(self, a, t + 1, bits))
                        return true;
                    continue;
                }
                const auto y = 1 + s[0] % b;
                if (t + 1 != goal + (y > 1) || (n > 1 && y > 3))
                    continue;
                // A length increase shifts the high output by one.
                Node v = y;
                unsigned lo = s[0] >= b;
                for (unsigned j = 1; j < d; ++j) {
                    const auto q = s[j] + lo;
                    lo = q >= b;
                    v = v * radix + a[j - 1] + q - b * lo;
                }
                if (allowed(v, d, n - 1, trace)) {
                    if (trace)
                        path.push_back(bits);
                    return true;
                }
            }
            return false;
        };
        // A sentinel one keeps the initial zero carries in the witness.
        if (visit(visit, x, 0, 1)) {
            row.possible = std::max(row.possible, n);
            return true;
        }
        row.impossible = n;
        return false;
    }

    bool find(Node u, unsigned d, unsigned n, Node *answer) {
        for (unsigned x = d == 0; x < (d ? radix : 4u); ++x) {
            const Node v = u * radix + x;
            if (!allowed(v, d + 1, n))
                continue;
            if (d + 1 == depth) {
                // A null answer requests a complete rejection table.
                if (!answer)
                    continue;
                *answer = v;
                return true;
            }
            if (find(v, d + 1, n, answer))
                return true;
        }
        return false;
    }

  public:
    Search(unsigned base, unsigned k)
        : b(base), width(std::bit_width(b)), radix(2 * b - 1), depth(k) {
        if (b < 3 || b > 2047 || !std::has_single_bit(b + 1) || depth < 2 || depth > 7)
            throw std::invalid_argument("expected b=2^L-1 from 3 to 2047 and depth 2..7");
        Node size = 1;
        for (unsigned j = 0; j < depth; ++j) {
            if (size > std::numeric_limits<Node>::max() / radix)
                throw std::invalid_argument("frame key too wide");
            size *= radix;
        }
    }

    void certify(unsigned n, bool boundary) {
        if (!n || n > 32)
            throw std::invalid_argument("gap count outside 1..32");
        Node start = 0;
        if (boundary)
            find(0, 0, n, nullptr);
        else if (find(0, 0, n + 1, &start))
            throw std::runtime_error("longer tight streak found");
        // Freeze the rejection table before looking for the lower bound.
        std::vector<std::array<Node, 3>> rows;
        for (unsigned d = 1; d <= depth; d++)
            for (auto [u, r] : table[d])
                if (r.impossible)
                    rows.push_back({d, u, r.impossible});
        std::sort(rows.begin(), rows.end());
        if (!boundary) {
            if (!find(0, 0, n, &start) || !allowed(start, depth, n, true) || path.size() != n)
                throw std::runtime_error("no attaining path");
            const auto a = decode(start, depth);
            for (unsigned j = 0; j < depth; j++)
                std::cout << (j ? " " : "") << a[j];
            std::cout << '\n';
            for (auto it = path.rbegin(); it != path.rend(); ++it) {
                if (it != path.rbegin())
                    std::cout << ' ';
                for (unsigned mask = std::bit_floor(*it) >> 1; mask; mask >>= 1)
                    std::cout << ((*it & mask) != 0);
            }
            std::cout << '\n';
        }
        for (auto [d, u, n0] : rows)
            std::cout << d << ' ' << u << ' ' << n0 << '\n';
    }
};

unsigned argument(const char *input) {
    std::size_t end = 0;
    auto val = std::stoul(input, &end);
    if (input[end] || val > std::numeric_limits<unsigned>::max())
        throw std::invalid_argument("bad integer");
    return static_cast<unsigned>(val);
}
} // namespace

int main(int argc, char **argv) {
    try {
        const bool boundary = argc == 5 && std::string(argv[4]) == "--boundary";
        if (argc != 4 && !boundary)
            throw std::invalid_argument("usage: five_pairs BASE PAIRS GAPS [--boundary]");
        std::ios::sync_with_stdio(false);
        Search(argument(argv[1]), argument(argv[2])).certify(argument(argv[3]), boundary);
        return 0;
    } catch (const std::exception &e) {
        std::cerr << e.what() << '\n';
        return 1;
    }
}
