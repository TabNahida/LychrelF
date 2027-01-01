// Direct fixed-width reverse-and-add and an independent pair of carry masks.
#include <array>
#include <charconv>
#include <cstdint>
#include <iostream>
#include <stdexcept>
#include <string_view>
#include <vector>

namespace {
using Mask = std::uint8_t;
using Count = std::uint64_t;
using Row = std::array<Count, 16>;
using Blocks = std::array<std::array<Count, 16>, 16>;
using Table = std::array<std::array<std::array<Mask, 10>, 10>, 16>;

Table make_table() {
    Table step{};
    // Enumerate the original pair sum and both incoming carries.
    for (unsigned q = 0; q <= 18; ++q)
        for (unsigned h = 0; h < 2; ++h)
            for (unsigned c = 0; c < 2; ++c) {
                auto high = q + h, low = q + c;
                auto inside = 2 * h + low / 10, outside = 2 * (high / 10) + c;
                for (unsigned set = 0; set < 16; ++set)
                    if (set >> inside & 1)
                        step[set][high % 10][low % 10] |= Mask(1u << outside);
            }
    return step;
}

unsigned reversed(unsigned x, int width) {
    unsigned y = 0;
    for (int i = 0; i < width; ++i) {
        y = y * 10 + x % 10;
        x /= 10;
    }
    return y;
}

void direct(int limit) {
    Table step = make_table();
    std::vector<Mask> previous{9}, shorter;
    unsigned scale = 1;
    for (int n = 1; n <= limit; ++n) {
        scale *= 10;
        std::vector<Mask> now(scale);
        for (unsigned x = 0; x < scale; ++x) {
            // Width is fixed even for x=0, and for x beginning or ending in zeros.
            unsigned sum = x + reversed(x, n);
            for (unsigned c = 0; c < 2; ++c) {
                unsigned y = sum + c;
                now[y % scale] |= Mask(1u << (2 * (y / scale) + c));
            }
        }
        Row mass{};
        Blocks joint{};
        Count empty = 0, first = 0, both = 0;
        for (unsigned y = 0; y < scale; ++y) {
            auto a = y / (scale / 10), b = y % 10;
            auto m = now[y], t = previous[y % (scale / 10)];
            auto by_columns =
                n == 1 ? (y % 2 ? 10 : 5) : step[shorter[y / 10 % (scale / 100)]][a][b];
            if (m != by_columns)
                throw std::logic_error("different central masks");
            ++mass[m];
            ++joint[m][t];
            if (!m && !t) {
                ++empty;
                if (y == reversed(y, n))
                    throw std::logic_error("a palindrome passed");
                if (empty == 1)
                    first = y;
            }
            if (m && t)
                ++both;
        }
        std::cout << n << " " << empty << " " << first << " " << both;
        for (auto value : mass)
            std::cout << " " << value;
        for (const auto &row : joint)
            for (auto value : row)
                std::cout << " " << value;
        std::cout << '\n';
        shorter.swap(previous);
        previous.swap(now);
    }
}

// List all central triples encountered in actual positive outputs. At
// most three surrounding digits per side suffice for the converse.
void triples() {
    std::array<unsigned, 1000> witness{};
    for (unsigned x = 1; x < 1000000000; ++x) {
        unsigned r = x, rev = 0;
        do {
            rev = 10 * rev + r % 10;
            r /= 10;
        } while (r);
        unsigned y = x + rev;
        unsigned j;
        if (y >= 100 && y < 1000)
            j = y;
        else if (y >= 10000 && y < 100000)
            j = y / 10 % 1000;
        else if (y >= 1000000 && y < 10000000)
            j = y / 100 % 1000;
        else if (y >= 100000000 && y < 1000000000)
            j = y / 1000 % 1000;
        else
            continue;
        if (!witness[j])
            witness[j] = x;
    }
    for (auto w : witness)
        std::cout << w << '\n';
}
} // namespace

int main(int argc, char **argv) try {
    if (argc != 2)
        throw std::invalid_argument("usage: decimal_obstruction 1..9 | --triples");
    std::string_view arg = argv[1];
    if (arg == "--triples")
        triples();
    else {
        int n = 0;
        auto [end, ec] = std::from_chars(arg.data(), arg.data() + arg.size(), n);
        if (ec != std::errc{} || end != arg.data() + arg.size() || n < 1 || n > 9)
            throw std::invalid_argument("choose a width between 1 and 9");
        direct(n);
    }
    std::cout.flush();
    if (!std::cout)
        throw std::runtime_error("write error");
} catch (const std::exception &e) {
    std::cerr << e.what() << '\n';
    return 1;
}
