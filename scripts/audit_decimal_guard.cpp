// Verify a decimal prefix calculation. A separate orbit replay checks
// the cuts against actual integers. Here we check *all* choices beyond
// each cut, using base-ten integer addition in both directions.
#include <algorithm>
#include <array>
#include <bit>
#include <charconv>
#include <chrono>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <stdexcept>
#include <string>
#include <string_view>
#include <vector>
namespace {
using Key = std::uint64_t;
using Clock = std::chrono::steady_clock;
void require(bool ok, const char *what) {
    if (!ok)
        throw std::runtime_error(what);
}
unsigned read(std::istream &f, int n) {
    unsigned x = 0;
    for (int i = 0; i < n; i++) {
        int v = f.get();
        require(v != EOF, "truncated cut");
        x |= unsigned(v) << (8 * i);
    }
    return x;
}
int positive(std::string_view a, int limit) {
    int v = 0;
    auto [p, ec] = std::from_chars(a.data(), a.data() + a.size(), v);
    require(ec == std::errc{} && p == a.data() + a.size() && v >= 1 && v <= limit, "bad argument");
    return v;
}

// The five-bit slots are for storage only. Sum blocks are evaluated as
// decimal integers using tables of three successive positions.
struct Decimal {
    struct Group {
        unsigned short high = 0, low = 0;
    };
    std::array<Group, 32768> parts{};
    std::array<Key, 1000> front{}, back{};
    Key power[13] = {1};
    Decimal() {
        for (int i = 1; i <= 12; i++)
            power[i] = 10 * power[i - 1];
        for (int a = 0; a <= 18; a++)
            for (int b = 0; b <= 18; b++)
                for (int c = 0; c <= 18; c++) {
                    auto &entry = parts[a + 32 * b + 1024 * c];
                    entry.high = 100 * a + 10 * b + c;
                    entry.low = 100 * c + 10 * b + a;
                    if (a < 10 && b < 10 && c < 10) {
                        front[entry.high] = a + 32 * b + 1024 * c;
                        back[entry.low] = a + 32 * b + 1024 * c;
                    }
                }
    }
    struct Sums {
        Key high, low;
    };
    Sums decode(Key w, int l) const {
        Key hi = 0, lo = 0;
        for (int k = 0; k < 12; k += 3) {
            auto v = parts[(w >> (5 * k)) & 32767];
            hi = hi * 1000 + v.high;
            lo += v.low * power[k];
        }
        return {hi / power[12 - l], lo};
    }
    Key encode(Key hi, Key lo, int l) const {
        hi *= power[12 - l];
        Key w = 0;
        for (int k = 0; k < 12; k += 3) {
            w += front[hi % 1000] << (5 * (9 - k));
            w += back[lo % 1000] << (5 * k);
            lo /= 1000;
            hi /= 1000;
        }
        return w;
    }
};
const Decimal decimal;
Key keep(int n) { return (Key(1) << (5 * n)) - 1; }

// A flat set with generation stamps. Collisions always compare the full key.
struct Collector {
    struct Slot {
        Key key = 0, epoch = 0;
    };
    std::vector<Slot> data;
    std::vector<Key> all;
    Key epoch = 0;
    explicit Collector(int limit) : data(std::bit_ceil(4u * limit)) { all.reserve(2 * limit); }
    void begin() {
        epoch++;
        all.clear();
    }
    void put(Key w) {
        Key h = (w ^ (w >> 27)) * 0x9e3779b97f4a7c15ULL;
        Key j = (h ^ (h >> 29)) & (data.size() - 1);
        while (data[j].epoch == epoch) {
            if (data[j].key == w)
                return;
            j = (j + 1) & (data.size() - 1);
        }
        data[j] = {w, epoch};
        all.push_back(w);
    }
};

struct Audit {
    int m, l = 0, limit;
    std::vector<Key> current{0}, input;
    Collector out;
    Key tested = 0, layers = 0;
    Audit(int depth, int cap) : m(depth), limit(cap), out(cap) {}
    void advance(std::istream &f, int grow, int first) {
        int count = int(read(f, 4)), run = int(read(f, 2)), pivot = int(read(f, 1)),
            cin = int(read(f, 1));
        require(count == m && run < count && pivot != 9 && pivot <= 18 && cin <= 1, "bad boundary");
        const int p = m - 1 - run;
        // The known part of the input ends at p with a non-nine, followed
        // by 'run' nines. A whole decimal expansion decides the possible
        // outward carries of each continuation.
        Key base = decimal.power[l];
        bool zero = false, one = false;
        for (Key w : current) {
            Key x = decimal.decode(w, l).high;
            zero |= x < base;
            one |= x + 1 >= base;
            if (zero && one)
                break;
        }
        int fixed = zero && one ? std::min(m, p + grow) : m;
        require(first < fixed, "mismatch not protected");
        int lost = m - fixed, starter = std::min(lost, 12);
        int take = std::min(12, l + lost);
        Key left[2]{};
        for (int b = 0; b <= 1; b++) {
            // Direct addition from p up to the first twelve exposed pairs.
            int carry = cin;
            for (int j = 0; j < starter + grow; j++) {
                int total = (j ? 9 : pivot) + carry;
                carry = total / 10;
                if (j >= grow) {
                    int a = j - grow;
                    int high = ((a ? 9 : pivot) + b) % 10;
                    left[b] += Key(high + total % 10) << (5 * a);
                }
            }
        }
        out.begin();
        tested += current.size();
        layers += l;
        int rim = run ? 9 : pivot;
        for (Key w : current) {
            auto [sum, raw] = decimal.decode(w, l);
            Key low = (raw + unsigned(pivot > 9)) % base;
            for (unsigned bit = 0; bit < 2; bit++) {
                Key high = sum + bit;
                unsigned b = high >= base;
                high -= b * base;
                if (grow && l)
                    high = ((rim + b) % 10) * decimal.power[l - 1] + high / 10;
                Key v = decimal.encode(high, low, l);
                out.put((left[b] + (v << (5 * starter))) & keep(take));
            }
        }
        while (int(out.all.size()) > limit) {
            require(take > 0, "cannot shorten");
            take--;
            input.swap(out.all);
            out.begin();
            for (Key v : input)
                out.put(v & keep(take));
        }
        require(!out.all.empty(), "empty set");
        current.swap(out.all);
        m = fixed;
        l = take;
    }
};
void verify(std::istream &cuts, std::istream &transcript, int depth, int steps, int cap,
            int width = 0, bool tails = false) {
    std::string name, bits, hits, counts, line, first;
    std::getline(transcript, line);
    require(line.starts_with("growth "), "missing growth");
    bits = line.substr(7);
    std::getline(transcript, hits);
    require(hits == "hits", "reference palindrome");
    std::getline(transcript, counts);
    require(counts.starts_with("mismatch "), "missing histogram");
    std::getline(transcript, line);
    require(line.starts_with("first "), "missing mismatch positions");
    first = line.substr(6);
    require(bits.size() == unsigned(steps) && first.size() == unsigned(steps) + 1 &&
                (width || first[0] == 'A'),
            "wrong length");
    if (width) {
        char c = first[0];
        int where = (c >= 'A' && c <= 'Z' ? c - 'A' : c >= 'a' && c <= 'z' ? c - 'a' + 26 : -1);
        require(0 <= where && where < depth, "unprotected initial mismatch");
    }
    Audit a(depth, cap);
    int n = width ? width : 3;
    auto start = Clock::now();
    for (int i = 0; i < steps; i++) {
        int e = bits[i] - '0';
        char c = first[i + 1];
        int j = (c >= 'A' && c <= 'Z' ? c - 'A' : c >= 'a' && c <= 'z' ? c - 'a' + 26 : -1);
        n += e;
        require((e == 0 || e == 1) && j >= 0 && j < n / 2, "invalid record");
        a.advance(cuts, e, j);
        if ((i + 1) % 100000 == 0)
            std::cerr << i + 1 << " " << a.m << " " << a.tested << " "
                      << std::chrono::duration<double>(Clock::now() - start).count() << std::endl;
    }
    require(cuts.get() == EOF && cuts.eof() && !cuts.bad(), "extra cuts or I/O error");
    std::cout << steps << " " << n << " " << a.m << " " << a.tested << " " << a.layers << "\n";
    if (tails) {
        for (Key x : a.current) {
            for (int j = 0; j < a.l; j++)
                std::cout << "0123456789ABCDEFGHI"[(x >> (5 * j)) & 31];
            std::cout << "\n";
        }
        require(bool(std::cout), "tail write error");
    }
}
} // namespace
int main(int argc, char **argv) try {
    const bool tails = argc == 9 && std::string_view(argv[8]) == "--tails";
    const bool reference = (argc == 8 || tails) && std::string_view(argv[6]) == "--reference";
    const bool explicitWidth =
        reference || ((argc == 8 || tails) && std::string_view(argv[6]) == "--width");
    require(argc == 6 || explicitWidth,
            "usage: audit_decimal_guard CUTS ORBIT K STEPS LIMIT "
            "[(--width|--reference) WIDTH [--tails]]");
    std::ifstream f(argv[1], std::ios::binary), g(argv[2]);
    require(f && g, "could not open input");
    int k = positive(argv[3], 100000000);
    int n = explicitWidth ? positive(argv[7], 100000000) : 0;
    require(!explicitWidth || (reference ? k <= n : 2 * k <= n), "inconsistent reference depth");
    verify(f, g, explicitWidth ? k : k + 3, positive(argv[4], 100000000), positive(argv[5], 65536),
           n, tails);
} catch (const std::exception &e) {
    std::cerr << e.what() << '\n';
    return 1;
}
