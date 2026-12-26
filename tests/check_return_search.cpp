// Exhaust small cut alphabets. Independently try every initial pair sum
// and ordinary inner / overflow outer high bit. Include the separate root.
#include "../scripts/return_cuts.hpp"
#include <map>
#include <tuple>

namespace {
using namespace lychrel::returns;
template <class T> void normalize(std::vector<T> &x) {
    if constexpr (std::is_same_v<T, Edge>) {
        std::sort(x.begin(), x.end(), [](const auto &a, const auto &b) {
            return std::tie(a.to, a.low, a.high) < std::tie(b.to, b.low, b.high);
        });
    } else
        std::sort(x.begin(), x.end());
    x.erase(std::unique(x.begin(), x.end()), x.end());
}

struct Control : Layout {
    using Layout::Layout;
    std::map<Key, std::vector<Key>> incoming;
    std::vector<Key> products;

    void generate(int i, Key k) {
        if (i == p) {
            if (std::popcount(std::uint64_t(k & choices)) == g)
                incoming[k];
            else
                products.push_back(k);
            return;
        }
        int j = index[i];
        if (j < 0) {
            for (int bit = 0; bit < 4; ++bit)
                generate(i + 1, k | plain(i, bit % 2, bit / 2));
        } else
            for (int z = -1; z <= n + 1; ++z) {
                for (int bits = 1; bits <= 3; ++bits) {
                    if ((bits & 1) && z > n)
                        continue;
                    if ((bits & 2) && z < 0)
                        continue;
                    generate(i + 1, k | slot(j, z, bits));
                }
            }
    }

    std::vector<Edge> brute(Key k, bool first) const {
        std::vector<Edge> result;
        for (I s = 0; s <= 2 * n; ++s)
            for (int high = 0; high < (1 << p); ++high) {
                I q = s, x = 0, y = 0;
                Key target = 0;
                int i = 0;
                for (; i < p; ++i) {
                    int j = index[i], f = (high >> i) & 1;
                    I c = 0, h = 0;
                    if (!first) {
                        c = j < 0 ? (k >> shift[i]) & 1 : bits(k, j) - 1;
                        h = j < 0 ? I((k >> (shift[i] + 1)) & 1) : read(k, j) - c;
                    }
                    int C = int((q + c) / b);
                    x = (q + c) % b;
                    if (j < 0) {
                        if ((q + f) / b != h)
                            break;
                        y = (q + f) % b;
                        target |= plain(i, C, f);
                    } else {
                        if (first && !f)
                            break;
                        I z = q - b * f;
                        if (z < -1 || z > n)
                            break;
                        y = h + f;
                        target |= slot(j, z + C, 1 << C);
                    }
                    if (y < int(first) || y >= b)
                        break;
                    q = x + y;
                }
                if (i == p && q == s)
                    result.push_back({target, x, y});
            }
        normalize(result);
        return result;
    }

    void expand(Key k, std::vector<Key> &exact) const {
        for (int i = 0; i < g; ++i)
            if (bits(k, i) == 3) {
                expand(k ^ (Key(1) << (2 * i)), exact);
                expand(k ^ (Key(2) << (2 * i)), exact);
                return;
            }
        exact.push_back(k);
    }
    void run(I base, const std::string &pattern) {
        Inward forward(pattern);
        Outward backward(pattern);
        radix(base);
        forward.radix(base);
        backward.radix(base);
        generate(0, 0);
        auto direct = [&](Key k, bool exterior) {
            auto v = brute(k, exterior);
            for (bool audit : {false, true}) {
                auto test = forward.edges(k, exterior, audit);
                normalize(test);
                if (test != v)
                    throw std::logic_error("forward labels");
            }
            if (!exterior)
                for (auto e : v)
                    incoming.at(e.to).push_back(k);
        };
        direct(0, true);
        for (auto &[k, v] : incoming)
            direct(k, false);
        auto inverse = [&](Key k) {
            std::vector<Key> sources, xs;
            expand(k, xs);
            for (Key x : xs) {
                if (!meet(x, k, choices))
                    throw std::logic_error("product membership");
                const auto &v = incoming.at(x);
                sources.insert(sources.end(), v.begin(), v.end());
            }
            normalize(sources);
            for (bool audit : {false, true}) {
                std::vector<Key> test;
                for (Key y : backward.edges(k, audit))
                    expand(y, test);
                normalize(test);
                if (sources != test)
                    throw std::logic_error("reverse labels");
            }
        };
        for (auto &[k, v] : incoming)
            inverse(k);
        for (Key k : products)
            inverse(k);
        std::cout << b << " " << pattern << " " << incoming.size() << " " << products.size() << '\n';
    }
};
} // namespace

int main() try {
    using namespace lychrel::returns;
    for (int b : {3, 4, 5, 7, 11, 14}) {
        for (std::string pattern : {"01", "001", "011", "0101", "0011", "0001", "00101"}) {
            if (b > 7 && pattern.size() == 5)
                continue;
            Control(pattern).run(b, pattern);
        }
    }
    for (auto [b, w, d, h] :
         {std::tuple{3921, "000000001", 0, 0}, std::tuple{3921, "001001001", 2800, 16},
          std::tuple{4501, "00000001", 3000, 9}, std::tuple{134216195, "000000001", 133690886, 119}}) {
        Search s(w);
        for (bool audit : {false, true}) {
            middles(s.digits, b - 1, s.forward.p, s.forward.g, audit);
            auto a = s.solve(b, 1000000, audit);
            if (a.kind == '?' || a.d != d || a.seed.size() != 2 * size_t(h))
                throw std::logic_error("shortest witnesses");
            if (h && s.solve(b, 1, audit).kind != '?')
                throw std::logic_error("guard");
        }
    }
    return 0;
} catch (const std::exception &e) {
    std::cerr << e.what() << std::endl;
    return 1;
}
