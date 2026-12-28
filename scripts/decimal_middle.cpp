// Shortest middle of an actual decimal return passing through a palindrome.
// The two outside words have been fixed. One choice per inner sum suffices.
#include <cstdint>
#include <array>
#include <iostream>
#include <stdexcept>
#include <string>
#include <vector>

namespace {
using Int = __int128_t;
using std::string;
Int scale[34];

// Reverse four digits at a time, retaining zeros in the prescribed width.
constexpr auto flip = [] {
    std::array<int, 10000> t{};
    for (int i = 0; i < 10000; i++)
        t[i] = i % 10 * 1000 + i / 10 % 10 * 100 + i / 100 % 10 * 10 + i / 1000;
    return t;
}();
template <class UInt> UInt reverseBlocks(UInt x, int w) {
    UInt y = 0;
    while (w >= 4) {
        y = y * 10000 + flip[x % 10000];
        x /= 10000;
        w -= 4;
    }
    while (w--) {
        y = y * 10 + x % 10;
        x /= 10;
    }
    return y;
}
Int reverse(Int x, int w) {
    return w <= 19 ? reverseBlocks(std::uint64_t(x), w) : reverseBlocks(__uint128_t(x), w);
}

struct Search {
    int p, mark, n[65];
    Int offset[65];
    std::uint64_t trials = 0;
    string sums;
    std::vector<string> hits;

    Search(const string &bits, const string &word, int t, int width)
        : p(int(bits.size())), mark(t) {
        if (bits.size() < 2 || bits.size() > 64 || word.size() != bits.size() || t < 0 || t > p ||
            width < 0 || width > 12)
            throw std::invalid_argument("bounds");
        n[0] = width;
        for (int i = 0; i < p; ++i) {
            int g = bits[i] - '0', k = word[i] - 'a';
            if ((g != 0 && g != 1) || k < 0 || k >= (g ? 22 : 4))
                throw std::invalid_argument("cut");
            n[i + 1] = n[i] + g;
            if (n[i + 1] > 33)
                throw std::invalid_argument("growth");
            int a = g ? k / 2 - 1 : -(k / 2);
            offset[i] = a * scale[n[i]] + (k & 1);
        }
    }

    // The first sum is linear in the pair sums. For a mark at
    // time zero, the enumeration uses identical input digits in each pair.
    bool accept(Int w) const {
        w += offset[0];
        if (w < 0 || w >= scale[n[1]])
            return false;
        for (int i = 1; i < p; ++i) {
            Int v = reverse(w, n[i]);
            if (i == mark && v != w)
                return false;
            w += v + offset[i];
            if (w < 0 || w >= scale[n[i + 1]])
                return false;
        }
        return mark != p || reverse(w, n[p]) == w;
    }

    void visit(int i, Int w) {
        int j = n[0] - 1 - i;
        if (j < i) {
            ++trials;
            if (!accept(w))
                return;
            if (hits.size() == 100000)
                throw std::runtime_error("hit cap, undecided");
            hits.push_back(sums.empty() ? "-" : sums);
            return;
        }
        bool equal = i == j || mark == 0;
        for (int q = 0; q <= 18; q += equal ? 2 : 1) {

            sums.push_back(char('a' + q));
            visit(i + 1, w + q * (scale[j] + (i == j ? 0 : scale[i])));
            sums.pop_back();
        }
    }
};
} // namespace

int main() try {
    scale[0] = 1;
    for (int j = 1; j <= 33; ++j)
        scale[j] = 10 * scale[j - 1];
    string bits, word;
    int t, n;
    while (std::cin >> bits) {
        if (!(std::cin >> word >> t >> n))
            throw std::invalid_argument("input");
        Search s(bits, word, t, n);
        s.visit(0, 0);
        std::cout << n << " " << s.trials << " " << s.hits.size();
        for (auto &x : s.hits)
            std::cout << " " << x;
        std::cout << '\n';
    }
    return 0;
} catch (const std::exception &e) {
    std::cerr << e.what() << '\n';
    return 1;
}
