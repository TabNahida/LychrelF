// Decimal reverse-and-add with the width change and the first unequal
// pair recorded at every step.  Position zero is the outermost pair.
#include "decimal_seed.hpp"
#include <algorithm>
#include <charconv>
#include <chrono>
#include <cstdint>
#include <iostream>
#include <fstream>
#include <stdexcept>
#include <string>
#include <string_view>
#include <vector>
#include "decimal_add.hpp"
using namespace orbit_digits;
using Clock = std::chrono::steady_clock;

int main(int argc, char **argv) try {
    const bool cuts = argc == 5 && std::string_view(argv[3]) == "--cuts";
    const bool periodic = argc == 5 && std::string_view(argv[3]) == "--matches";
    Index period = 0;
    if (periodic) {
        std::string_view s = argv[4];
        auto [end, error] = std::from_chars(s.data(), s.data() + s.size(), period);
        if (error != std::errc{} || end != s.data() + s.size() || !period)
            throw std::invalid_argument("invalid period");
    }
    if (!cuts && !periodic && argc != 3 && !(argc == 4 && std::string_view(argv[3]) == "scalar"))
        throw std::invalid_argument(
            "usage: decimal_orbit (SEED|-) STEPS [scalar | --cuts FILE | --matches PERIOD]");
    std::string seed = orbit_digits::read_seed(argv[1]), arg = argv[2];
    Index t = 0;
    auto [p, ec] = std::from_chars(arg.data(), arg.data() + arg.size(), t);
    if (seed.empty() || seed[0] == '0' || seed.size() > 100000000 ||
        seed.find_first_not_of("0123456789") != std::string::npos || ec != std::errc{} ||
        p != arg.data() + arg.size() || t < 1 || t > 100000000)
        throw std::invalid_argument("invalid seed or step count");
    auto start = Clock::now();
    auto add = routine(argc == 4);
    std::ifstream tape;
    if (cuts) {
        tape.open(argv[4], std::ios::binary);
        if (!tape)
            throw std::runtime_error("cannot open cut file");
    }
    Index n = seed.size();
    std::vector<Byte> x(n + t), y(n + t);
    for (Index i = 0; i < n; ++i)
        x[i] = seed[n - i - 1] - '0';
    std::string growth(t, '0'), border;
    border.reserve(t + 1);
    std::vector<Index> histogram, hits;
    for (Index i = 0; i <= t; ++i) {
        Index j = 0;
        while (j < n / 2 && x[j] == x[n - j - 1])
            ++j;
        if (j == n / 2) {
            hits.push_back(i);
            border += '-';
        } else {
            if (j < 52)
                border += char((j < 26 ? 'A' : 'a' - 26) + j);
            else
                border += '[' + std::to_string(j) + ']';
            if (j >= histogram.size())
                histogram.resize(j + 1);
            ++histogram[j];
        }
        if (periodic && i && i % period == 0) {
            Index a = 0, b = 0, c = 0;
            while (a < seed.size() && x[n - 1 - a] == seed[a] - '0')
                ++a;
            while (b < seed.size() && x[b] == seed[seed.size() - 1 - b] - '0')
                ++b;
            while (c < seed.size() &&
                   x[n - 1 - c] + x[c] == seed[c] + seed[seed.size() - 1 - c] - 2 * '0')
                ++c;
            std::cout << "return " << i / period << " " << a << " " << b << " " << c << "\n";
        }
        if (i == t)
            break;
        if (cuts) {
            auto read = [&](unsigned bytes) {
                unsigned v = 0;
                for (unsigned z = 0; z < bytes; z++) {
                    int c = tape.get();
                    if (c == EOF)
                        throw std::runtime_error("truncated cut file");
                    v += unsigned(c) << (8 * z);
                }
                return v;
            };
            auto sum = [&](unsigned p) { return p < n ? int(x[p] + x[n - 1 - p]) : 0; };
            unsigned m = read(4), r = read(2);
            if (!m || m > 100000003)
                throw std::runtime_error("bad cut");
            unsigned p = m;
            while (p && sum(p - 1) == 9)
                --p;
            if (!p || m - p != r || int(read(1)) != sum(p - 1))
                throw std::runtime_error("incorrect boundary sum");
            --p;
            while (p && sum(p - 1) == 9)
                --p;
            if (read(1) != (p && sum(p - 1) >= 10))
                throw std::runtime_error("incorrect boundary carry");
        }
        int e = add(x.data(), y.data(), n);
        n += e;
        growth[i] += e;
        x.swap(y);
    }
    if (cuts && (tape.get() != EOF || !tape.eof() || tape.bad()))
        throw std::runtime_error("extra cuts or I/O error");
    std::cerr << (add == plain ? "scalar" : "avx2") << " "
              << std::chrono::duration<double>(Clock::now() - start).count() << " seconds\n";
    std::cout << "growth " << growth << "\nhits";
    for (auto k : hits)
        std::cout << " " << k;
    std::cout << "\nmismatch";
    for (auto k : histogram)
        std::cout << " " << k;
    std::cout << "\nfirst " << border << "\nlast ";
    for (Index i = n; i > 0; --i)
        std::cout.put('0' + x[i - 1]);
    std::cout << std::endl;
    if (!std::cout)
        throw std::runtime_error("write error");
} catch (const std::exception &e) {
    std::cerr << e.what() << "\n";
    return 1;
}
