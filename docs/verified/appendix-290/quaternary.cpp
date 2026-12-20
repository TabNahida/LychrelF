// Exact base-four reverse-and-add, 32 quaternary digits per little-endian word.
// Input lines: positive hexadecimal integer, number of additions (decimal).
// Emit one row for every time including zero. Continue even after palindromes.
#include <bit>
#include <charconv>
#include <cstdint>
#include <iomanip>
#include <iostream>
#include <stdexcept>
#include <string>
#include <vector>

using Word = std::uint64_t;
using Number = std::vector<Word>;

Word flip(Word x) {
    // Within each octet swap digit pairs, then nibbles, then reverse the bytes.
    constexpr Word a = 0x3333333333333333ULL;
    constexpr Word b = 0x0f0f0f0f0f0f0f0fULL;
    x = ((x & a) << 2) | ((x >> 2) & a);
    x = ((x & b) << 4) | ((x >> 4) & b);
    return __builtin_bswap64(x);
}

Word parse(const char* first, const char* last, int radix) {
    Word value;
    auto [ptr, ec] = std::from_chars(first, last, value, radix);
    if (ec != std::errc{} || ptr != last) throw std::runtime_error("invalid integer");
    return value;
}

Number from_hex(const std::string& hex) {
    if (hex.empty() || hex.front() == '0') throw std::runtime_error("expected canonical positive hex");
    Number x;
    for (std::size_t end = hex.size(); end;) {
        std::size_t begin = end > 16 ? end - 16 : 0;
        x.push_back(parse(hex.data() + begin, hex.data() + end, 16));
        end = begin;
    }
    return x;
}

void reverse(const Number& x, Number& r, unsigned skip) {
    r.resize(x.size());
    // The most significant word has 'skip' unused bits, an even integer
    // in [0,62]. They become low zeros in the raw reversal.
    Word high = 0;
    for (std::size_t i = 0; i < x.size(); ++i) {
        const Word w = flip(x[i]);
        r[x.size() - i - 1] = high | (w >> skip);
        high = skip == 0 ? 0 : (w << (64 - skip));
    }
}

void add(Number& x, const Number& r) {
    Word carry = 0;
    for (std::size_t i = 0; i < x.size(); ++i) {
        const Word y = x[i] + carry;
        const Word z = y + r[i];
        carry = (y < x[i]) | (z < y);
        x[i] = z;
    }
    if (carry) x.push_back(1);
}

void run(Number x, Word steps) {
    Number r;
    for (Word t = 0;; ++t) {
        const unsigned unused = std::countl_zero(x.back()) / 2;
        const auto width = x.size() * 32 - unused;
        reverse(x, r, 2 * unused);
        std::size_t i = 0;
        while (i < x.size() && x[i] == r[i]) ++i;
        std::cout << t << ' ' << width << ' ';
        if (i == x.size()) std::cout << -1;
        else std::cout << (32 * i + std::countr_zero(x[i] ^ r[i]) / 2);
        if (t == 0 || t == steps || t == 100000 || std::has_single_bit(t)) {
            std::cout << ' ' << std::hex << x.back() << std::setfill('0');
            for (std::size_t k = x.size() - 1; k;) std::cout << std::setw(16) << x[--k];
            std::cout << std::dec;
        }
        std::cout << '\n';
        if (t == steps) return;
        add(x, r);
    }
}

int main() {
    std::ios::sync_with_stdio(false);
    std::cin.tie(nullptr);
    try {
        std::string seed, stop;
        while (std::cin >> seed) {
            if (!(std::cin >> stop)) throw std::runtime_error("missing step limit");
            run(from_hex(seed), parse(stop.data(), stop.data() + stop.size(), 10));
        }
        std::cout.flush();
        if (!std::cin.eof() || !std::cout) throw std::runtime_error("I/O failure");
    } catch (const std::exception& e) {
        std::cerr << e.what() << '\n';
        return 1;
    }
}
