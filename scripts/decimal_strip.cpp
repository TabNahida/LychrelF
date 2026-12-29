// Decimal cut histories and their ambiguity. See docs/decimal-strip.md.
// All positions, except widths, are zero-based and counted from either end.
#include "decimal_switch.hpp"
#include <algorithm>
#include <cstdlib>
#include <array>
#include <charconv>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <stdexcept>
#include <string>
#include <vector>

namespace {
using std::string;
using std::size_t;
using Count = std::uint64_t;

void require(bool value, const char* why) {
    if (!value) throw std::runtime_error(why);
}

int sum(const string& x, size_t j) {
    return (x[j]-'0') + (x[x.size()-1-j]-'0');
}

string step(const string& x) {
    int carry = 0;
    string y(x.size(), '0');
    for (size_t j = x.size(); j-- > 0;) {
        int v = sum(x, j) + carry;
        y[j] += v % 10;
        carry = v / 10;
    }
    if (carry) y.insert(y.begin(), '1');
    return y;
}

// Independently inspect the four output digits, without testing the neighbours.
int by_digits(const string& y, size_t j, int q) {
    size_t i = y.size()-1-j;
    bool plus = q <= 9 && y[j] < '9' && y[j+1] > '0' && y[i] > '0' && y[i-1] < '9';
    bool minus = q >= 9 && y[j] > '0' && y[j+1] < '9' && y[i] < '9' && y[i-1] > '0';
    require(!plus || !minus, "two directions at one pair");
    return int(plus) - int(minus);
}

struct Cut {
    int a = 0, c = 0;
    bool operator==(const Cut&) const = default;

    void advance(int q, int d, int high) {
        a = q + 10*a - d*high;
        c = (q+c)/10;
        require(a >= -1 && a < d, "bad high offset");
    }
};

void profile(const string& x) {
    size_t w = x.size();
    require(w >= 2 && x.front() != '0' && x.find_first_not_of("0123456789") == string::npos,
            "expected a positive decimal integer with at least two digits");
    auto y = step(x);
    bool gain = y.size() > w;
    string other = x;
    std::array<Count, 19> fixed{}, changed{};
    for (size_t j = 1; j < w/2; ++j) {
        int q = sum(x, j);
        int dir = 0;
        if (gain && j%2 == 0 && 2*j+3 <= w) {
            dir = decimal_switch::by_sums(sum(x, j-1), q, sum(x, j+1));
            require(dir == by_digits(y, j, q), "inconsistent tests");
        }
        if (dir) {
            ++changed[q];
            int p = q + 9*dir;
            other[j] = char('0'+std::min(9, p));
            other[w-1-j] = char('0'+std::max(0, p-9));
        } else {
            ++fixed[q];
        }
    }
    // Switch every available pair at once, including adjacent blocks.
    auto z = step(other);
    require(y.size()==z.size(), "different width");
    Cut a, b;
    size_t depth = 2*((w+3)/4);
    for (size_t j = 0; j < depth; ++j) {
        a.advance(sum(x, j), gain ? 10 : 1, y[j]-'0');
        b.advance(sum(other, j), gain ? 10 : 1, z[j]-'0');
        if (j%2 == 1) require(a == b, "different even cuts");
    }
    for (size_t j = 0; 2*j < y.size(); ++j)
        require(sum(y, j) == sum(z, j), "different output sums");
    require(step(y) == step(z), "different second images");
    std::cout << w << ' ' << sum(x, 0) << ' ' << gain;
    for (auto v : fixed) std::cout << ' ' << v;
    for (auto v : changed) std::cout << ' ' << v;
    std::cout << '\n';
}

// A prospective replacement of two adjacent sums. The two place-value
// equations determine both output blocks exactly, including leading zeros.
struct Row {
    std::vector<Cut> cut;
    int d;
    Row(const string& x, const string& y) : cut(x.size()/2+1), d(y.size()>x.size() ? 10 : 1) {
        for (size_t i = 0; i+1 < cut.size(); ++i) {
            cut[i+1] = cut[i];
            cut[i+1].advance(sum(x, i), d, y[i]-'0');
        }
    }

    bool follow(size_t i, int& x, int& y) const {
        int hi = 10*x + y + 100*cut[i].a - cut[i+2].a;
        int lo = x + 10*y + cut[i].c - 100*cut[i+2].c;
        if (hi < 0 || hi >= 100*d || lo < 0 || lo >= 100 || hi%d) return false;
        hi /= d;
        if (!i && hi < 10) return false;
        x = hi/10 + lo%10;
        y = hi%10 + lo/10;
        return true;
    }
};

struct Survey {
    string pattern;
    Count windows = 0, positions = 0, distinct = 0, alternatives = 0, unit = 0;

    void inspect(const std::array<string, 9>& words, const string& growth, unsigned start) {
        if (growth.compare(0, pattern.size(), pattern)) return;
        ++windows;
        const auto& seed = words[0];
        std::vector<Row> rows;
        for (size_t i = 0; i < pattern.size(); ++i) rows.emplace_back(words[i], words[i+1]);
        for (size_t j = 0; j+2 <= seed.size()/2; ++j) {
            bool some = false;
            ++positions;
            int q = sum(seed, j), r = sum(seed, j+1);
            for (int u = j ? 0 : 1; u <= 18; ++u) {
                for (int v = 0; v <= 18; ++v) {
                    if (u == q && v == r) continue;
                    int x = u, y = v;
                    bool ok = true;
                    for (size_t i = 0; i < rows.size(); ++i) {
                        if (!rows[i].follow(j, x, y) ||
                            (x == sum(words[i+1], j) && y == sum(words[i+1], j+1))) {
                            ok = false;
                            break;
                        }
                    }
                    if (ok) {
                        // At an open boundary these are local equations.
                        // Verify on a genuine integer before recording a hit.
                        string other = seed;
                        other[j] = char('0'+std::min(9, u));
                        other[j+1] = char('0'+std::min(9, v));
                        other[seed.size()-1-j] = char('0'+std::max(0, u-9));
                        other[seed.size()-2-j] = char('0'+std::max(0, v-9));
                        for (size_t i = 0; i < rows.size(); ++i) {
                            auto after = step(other);
                            Row check(other, after);
                            require(rows[i].d == check.d && rows[i].cut[j] == check.cut[j] &&
                                    rows[i].cut[j+2] == check.cut[j+2], "boundary replay failed");
                            require(sum(words[i+1], j) != sum(after, j) ||
                                    sum(words[i+1], j+1) != sum(after, j+1), "sums merged");
                            other = std::move(after);
                        }
                        if (!alternatives)
                            std::cout << "first " << pattern << ' ' << start << ' ' << j
                                      << ' ' << q << ' ' << r << ' ' << u << ' ' << v << '\n';
                        some = true;
                        ++alternatives;
                        if (std::abs(q-u)+std::abs(r-v) == 1) ++unit;
                    }
                }
            }
            if (some) ++distinct;
        }
    }

    void finish() const {
        std::cout << "total " << pattern << ' ' << windows << ' ' << positions << ' '
                  << distinct << ' ' << alternatives << ' ' << unit << '\n';
    }
};

void survey(unsigned count) {
    Survey short_case{"10000"}, long_case{"00010000"};
    std::array<string, 9> words;
    words.front() = "196";
    for (size_t i = 1; i < words.size(); ++i) words[i] = step(words[i-1]);
    for (unsigned t = 0; t < count; ++t) {
        string growth;
        for (size_t i = 1; i < words.size(); ++i)
            growth.push_back(words[i].size() > words[i-1].size() ? '1' : '0');
        short_case.inspect(words, growth, t);
        long_case.inspect(words, growth, t);
        std::rotate(words.begin(), words.begin()+1, words.end());
        words.back() = step(words[words.size()-2]);
    }
    short_case.finish();
    long_case.finish();
}
} // namespace

int main(int argc, char** argv) try {
    require(argc == 3, "usage: decimal_strip --survey STARTS | --profile FILE (or - for stdin)");
    string option = argv[1], arg = argv[2];
    if (option == "--survey") {
        unsigned n = 0;
        auto [ptr, ec] = std::from_chars(arg.data(), arg.data()+arg.size(), n);
        require(ec == std::errc() && ptr == arg.data()+arg.size() && n > 0, "bad start count");
        survey(n);
    } else if (option == "--profile") {
        std::ifstream file;
        if (arg != "-") file.open(arg);
        std::istream& in = arg == "-" ? std::cin : file;
        std::string s;
        bool found = false;
        while (in >> s) {
            profile(s);
            found = true;
        }
        require(found && in.eof(), "expected decimal input");
    } else {
        throw std::runtime_error("unknown operation");
    }
    return 0;
} catch (const std::exception& e) {
    std::cerr << e.what() << '\n';
    return 1;
}
