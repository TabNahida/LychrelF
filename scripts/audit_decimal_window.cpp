// Independent reader for the decimal window and density certificates. No packed arithmetic,
// carry shortcut, search code, or previously claimed visit times are used here.
#include <algorithm>
#include <array>
#include <charconv>
#include <cstdint>
#include <cstdio>
#include <iostream>
#include <memory>
#include <stdexcept>
#include <string_view>
#include <vector>

namespace {
using Index = std::uint32_t;
using Count = std::uint64_t;
using Wide = __uint128_t;
constexpr int depth_limit = 37;
constexpr Index first_node = 256;

int argument(std::string_view s, int lower, int upper) {
    int n;
    auto [end, error] = std::from_chars(s.begin(), s.end(), n);
    if (error != std::errc{} || end != s.end() || n < lower || n > upper)
        throw std::invalid_argument("argument out of range");
    return n;
}

class Input {
    struct Close { void operator()(FILE *p) const { std::fclose(p); } };
    std::unique_ptr<FILE, Close> file;
    unsigned char buf[65536];
    std::size_t used = 0, size = 0;
public:
    explicit Input(const char *path) : file(std::fopen(path, "rb")) {
        if (!file)
            throw std::runtime_error("cannot read certificate");
    }

    int next() {
        if (used == size) {
            used = 0;
            size = std::fread(buf, 1, sizeof buf, file.get());
            if (std::ferror(file.get()))
                throw std::runtime_error("read error");
            if (!size)
                return -1;
        }
        return buf[used++];
    }
};

// Child references below first_node are literal prices. Only two
// adjacent levels of the forest need to be resident. Grow without moving rows.
class Tree {
    struct Row {
        Index extreme, child[19];
    };
    static constexpr Index chunk = 1 << 15;
    std::vector<std::unique_ptr<Row[]>> blocks;

    bool density = false;

    const Row &at(Index i) const {
        i -= first_node;
        return blocks[i / chunk][i % chunk];
    }
    Index read(Input &in, int k) {
        int c = in.next();
        if (c < 0)
            throw std::runtime_error("truncated certificate");
        if (c != 255) {
            if (!k || (!density && c >= 224))
                throw std::runtime_error("invalid leaf");
            return Index(c);
        }
        if (k == depth_limit || rows >= 1000000000)
            throw std::length_error("tree too large");
        if (rows % chunk == 0)
            blocks.emplace_back(std::make_unique_for_overwrite<Row[]>(chunk));
        Row &row = blocks.back()[rows % chunk];
        Index id = first_node + rows++;
        row.extreme = density ? 0 : 255;
        for (int q = !k; q <= 18; ++q) {
            Index child = read(in, k + 1);
            row.child[q] = child;
            row.extreme = density ? std::max(row.extreme, score(child))
                                  : std::min(row.extreme, score(child));
        }
        return id;
    }

public:
    Index root = 0, rows = 0;
    // A palindrome has even opposite sums, including zero padding.
    // A short leaf bounds every continuation, even when the general
    // price of an internal vertex is attained on an odd child.
    Index palindrome(Index i, bool outer = true) const {
        if (i < first_node)
            return i;
        Index best = 255;
        for (Index q = outer ? 2 : 0; q <= 18; q += 2)
            best = std::min(best, palindrome(descend(i, q), false));
        return best;
    }
    Tree() = default; // d(q,0) = 0
    explicit Tree(Input &in, bool upper = false) : density(upper) { root = read(in, 0); }
    Index score(Index i) const { return i < first_node ? i : at(i).extreme; }
    Index descend(Index i, unsigned q) const { return i < first_node ? i : at(i).child[q]; }
};

struct Prefix {
    Wide left = 0, right = 0, scale = 1;
    Index node;
    int size = 0;
    Prefix extend(const Tree &tree, unsigned q) const {
        return {left * 10 + q, right + scale * q, scale * 10, tree.descend(node, q), size + 1};
    }
};

struct Stats {
    Count leaves = 0, nontrivial = 0;
    int depth = 0;
};

class Check {
    const Tree &now, &fewer;
    const Index weight, allowance; // weight = 0 selects the visit-time forest

    // The two integers are ordinary overlapping end blocks. Compare their
    // actual decimal digits, dropping the innermost high digit on overflow.
    template<class N> bool edge(N high, N low, int k, Index price) const {
        unsigned char digits[depth_limit + 1];
        for (int j = k; j >= 0; --j) {
            digits[j] = high % 10;
            high /= 10;
        }
        int offset = !digits[0];
        Index stay = now.root, hit = fewer.root;
        bool match = true;
        for (int j = 0; j < k; ++j) {
            unsigned x = digits[offset + j], y = low % 10;
            low /= 10;
            if (j == 0 && !x)
                return false;
            stay = now.descend(stay, x + y);
            if (!weight)
                hit = fewer.descend(hit, x + y);
            if (x != y)
                match = false;
            if (weight) {
                if (stay < first_node && (!match || weight + stay <= price + allowance))
                    break;
            } else if (hit < first_node && (hit + 1 >= price || (!match && stay < first_node))) {
                break;
            }
        }
        if (weight)
            return weight * match + now.score(stay) <= allowance + price;
        return price <= 1 + fewer.score(hit) || (!match && price <= 1 + now.score(stay));
    }

    bool visit(Prefix p, Stats &s) const {
        if (p.node >= first_node) {
            for (unsigned q = 0; q <= 18; ++q)
                if (!visit(p.extend(now, q), s))
                    return false;
            return true;
        }
        ++s.leaves;
        s.depth = std::max(s.depth, p.size);
        if (!weight && p.node <= 1)
            return true;
        ++s.nontrivial;
        for (unsigned e : {0u, 1u}) {
            bool valid = p.size <= 18
                ? edge<Count>(p.left + e, p.right, p.size, p.node)
                : edge<Wide>(p.left + e, p.right, p.size, p.node);
            if (!valid)
                return false;
        }
        return true;
    }

public:
    Check(const Tree &current, const Tree &previous, Index b = 0, Index a = 0)
        : now(current), fewer(previous), weight(b), allowance(a) {}
    Stats run() const {
        std::vector<Prefix> jobs;
        auto collect = [&](auto &&self, Prefix p) -> void {
            if (p.size >= 3 || p.node < first_node)
                jobs.push_back(p);
            else
                for (unsigned d = !p.size; d <= 18; ++d)
                    self(self, p.extend(now, d));
        };
        collect(collect, Prefix{.node = now.root});
        int bad = 0, depth = 0;
        Count leaves = 0, tested = 0;
#pragma omp parallel for schedule(dynamic, 4) reduction(+ : bad, leaves, tested) reduction(max : depth)
        for (int i = 0; i < int(jobs.size()); ++i) {
            Stats s;
            bad += !visit(jobs[i], s);
            leaves += s.leaves;
            tested += s.nontrivial;
            depth = std::max(depth, s.depth);
        }
        if (bad || leaves != 18ull * now.rows)
            throw std::runtime_error("invalid local bound");
        return {leaves, tested, depth};
    }
};
} // namespace

int main(int argc, char **argv) try {
    if (argc == 6 && std::string_view(argv[2]) == "density") {
        Index b = argument(argv[3], 1, 1000000), a = argument(argv[4], 1, 1000000);
        Index c = argument(argv[5], 0, 254);
        Input in(argv[1]);
        Tree tree(in, true);
        if (in.next() != -1 || tree.score(tree.root) > c)
            throw std::runtime_error("length or price out of range");
        Stats s = Check(tree, tree, b, a).run();
        std::cout << b << ' ' << tree.score(tree.root) << ' ' << tree.rows << ' '
                  << s.leaves << ' ' << s.depth << ' ' << 2 * s.nontrivial << std::endl;
        return 0;
    }
    bool even = argc == 5 && std::string_view(argv[4]) == "even";
    if (argc != 4 && !even)
        throw std::invalid_argument("usage: audit_decimal_window FILE (VISITS MINIMUM [even] | density B A C)");
    int levels = argument(argv[2], 1, 18);
    Index target = argument(argv[3], 1, 223);
    Input in(argv[1]);
    Tree previous;
    for (int r = 1; r <= levels; ++r) {
        Tree current(in);
        Stats s = Check(current, previous).run();
        std::cout << r << ' ' << current.score(current.root) << ' ' << current.rows << ' '
                  << s.leaves << ' ' << s.depth << ' ' << 2 * s.nontrivial << std::endl;
        previous = std::move(current);
    }
    if (in.next() != -1)
        throw std::runtime_error("trailing data");
    Index bound = even ? previous.palindrome(previous.root) : previous.score(previous.root);
    if (even)
        std::cout << "even " << bound << std::endl;
    if (bound < target)
        throw std::runtime_error("claimed bound not reached");
} catch (const std::exception &error) {
    std::cerr << error.what() << '\n';
    return 1;
}
