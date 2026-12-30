// Recover one decimal ancestor for a fixed sequence of width changes.
// Read a positive target on stdin. The first bit describes the LAST addition.
// A zero-width search frontier proves impossibility. A resource limit never does.
#include <algorithm>
#include <cstdint>
#include <iostream>
#include <limits>
#include <stdexcept>
#include <string>
#include <vector>

namespace {
using std::string;
using std::vector;
using Id = std::uint32_t;
using Wide = std::uint64_t;
void require(bool ok, const char *msg) {
    if (!ok)
        throw std::runtime_error(msg);
}

// The last addition has a literal output. At a fixed width, its low residue
// and the high carry determine the input pair sum uniquely.
struct Profile {
    vector<int> sums;
    int width, center = -1;
    bool read(const string &word, int g) {
        width = int(word.size()) - g;
        if (width < 2 || (g && word[0] != '1'))
            return false;
        int h = g, c = 0;
        for (int j = 0; j < width / 2; ++j) {
            int lo = word[word.size() - 1 - j] - '0', hi = word[j + g] - '0';
            int q = lo - c;
            if (q < hi + 10 * h - 1)
                q += 10;
            h = hi + 10 * h - q;
            c = (q + c) / 10;
            if (h < 0 || h > 1 || q < 0 || q > 18 || (!j && !q))
                return false;
            sums.push_back(q);
        }
        if (width % 2 == 0)
            return h == c;
        int twice = word[g + width / 2] - '0' + 10 * h - c;
        center = twice / 2;
        return twice % 2 == 0 && 0 <= twice && twice <= 18;
    }
};

// A carry pair represents S(X) + a*10^length(X) + c = Y at the cut.
// S uses a fixed-width reversal. Radix 4 covers a = -1,0 and c = 0,1.
// When Y has one extra digit the radix is 22 and a ranges from -1 to 9.
struct Move {
    Id next;
    int q;
};
struct Layer {
    int scale;
    Id radix;
    vector<vector<Move>> moves;
    explicit Layer(int s) : scale(s), radix(2 * (s + 1)), moves(19 * radix) {
        for (Id v = 0; v < radix; ++v) {
            int a = int(v / 2) - 1, c = v % 2;
            for (int q = 0; q <= 18; ++q) {
                int lo = (q + c) % 10;
                for (int hi = 0; hi < 10; ++hi) {
                    int u = q + 10 * a - scale * hi;
                    if (-1 <= u && u < scale) {
                        Id cut = 2 * (u + 1) + (q + c) / 10;
                        moves[19 * v + lo + hi].push_back({cut, q});
                    }
                }
            }
        }
    }
};

using Layers = vector<Layer>;
// Precompute only two halves of the time interval. Their Cartesian product
// is traversed lazily and only for reachable cuts of the current column.
struct Factor {
    Id size = 1;
    vector<Id> index;
    vector<Move> data;
    Factor(const Layers &time, int begin, int end) {
        for (int i = begin; i < end; ++i)
            size *= time[i].radix;
        for (Id v = 0; v < size; ++v) {
            for (int p = 0; p <= 18; ++p) {
                index.push_back(Id(data.size()));
                expand(time, begin, end, v, p, 0, 1);
            }
        }
        index.push_back(Id(data.size()));
    }
    void expand(const Layers &time, int i, int end, Id v, int p, Id out, Id mul) {
        if (i == end) {
            require(data.size() < std::numeric_limits<Id>::max(), "transition table too large");
            data.push_back({out, p});
            return;
        }
        const auto &layer = time[i];
        auto b = layer.radix;
        for (auto [z, q] : layer.moves[19 * (v % b) + p])
            expand(time, i + 1, end, v / b, q, out + z * mul, mul * b);
    }
};

struct Search {
    const Profile &goal;
    Layers time;
    vector<Id> place, live, next;
    vector<int> leading;
    vector<Wide> seen;
    int width, split = 0;
    Search(const Profile &p, const string &bits) : goal(p), width(p.width) {
        Wide product = 1;
        for (char c : bits) {
            width -= c == '1';
            place.push_back(Id(product));
            time.emplace_back(c == '1' ? 10 : 1);
            product *= time.back().radix;
            require(product <= std::numeric_limits<Id>::max(), "cut space exceeds 32 bits");
        }
        auto best = product;
        for (int i = 0; i < int(time.size()); ++i) {
            Wide cost = std::max<Wide>(place[i], product / place[i]);
            if (cost < best) {
                best = cost;
                split = i;
            }
        }
        seen.resize((product + 63) / 64);
    }

    // Initially a=c=0. The input cannot start with zero. When the width
    // grows, the high output digit must be one.
    void start(int i, int p, Id state) {
        if (i == int(time.size())) {
            live.push_back(state);
            leading.push_back(p);
            return;
        }
        const auto &layer = time[i];
        for (auto [z, q] : layer.moves[19 * 2 + p]) {
            if (q == 0 || (layer.scale == 10 && q - (int(z / 2) - 1) != 10))
                continue;
            start(i + 1, q, state + place[i] * z);
        }
    }

    // At the seam the earliest word has at most one digit left. Compute
    // every later central word directly, retaining its leading zeros.
    bool finish(Id state, std::int64_t x) const {
        int m = width % 2;
        for (int i = int(time.size()) - 1; i >= 0; --i) {
            int v = (state / place[i]) % time[i].radix;
            std::int64_t r = x, y = 0, b = 1;
            for (int t = 0; t < m; ++t) {
                y = 10 * y + r % 10;
                r /= 10;
                b *= 10;
            }
            x += y + (v / 2 - 1) * b + v % 2;
            if (x < 0 || x >= time[i].scale * b)
                return false;
            m += time[i].scale == 10;
        }
        require(m == goal.width - 2 * (width / 2), "central width mismatch");
        vector<int> digits;
        for (int i = 0; i < m; ++i) {
            digits.push_back(int(x % 10));
            x /= 10;
        }
        for (int i = 0; i < m / 2; ++i)
            if (digits[i] + digits[m - 1 - i] != goal.sums[width / 2 + i])
                return false;
        return m % 2 == 0 || digits[m / 2] == goal.center;
    }

    void column(const Factor &a, const Factor &b, int p, vector<Id> *parent) {
        next.clear();
        require(live.size() <= (1u << 27), "too many simultaneous cuts");
        for (Id t = 0; t < live.size(); ++t) {
            Id v = live[t], row = 19 * (v % a.size) + p, base = 19 * (v / a.size);
            for (Id i = a.index[row]; i < a.index[row + 1]; ++i) {
                auto [lo, q] = a.data[i];
                for (Id j = b.index[base + q]; j < b.index[base + q + 1]; ++j) {
                    auto [hi, sum] = b.data[j];
                    Id key = lo + a.size * hi;
                    Wide mask = Wide(1) << (key % 64);
                    if (seen[key / 64] & mask)
                        continue;
                    seen[key / 64] |= mask;
                    next.push_back(key);
                    if (parent)
                        parent->push_back(32 * t + sum);
                }
            }
        }
        for (auto v : next)
            seen[v / 64] = 0;
        live.swap(next);
    }

    string solve() {
        constexpr int chunk = 160;
        int end = width / 2;
        start(0, goal.sums.front(), 0);
        if (live.empty())
            return "none";
        Factor a(time, 0, split), b(time, split, int(time.size()));
        vector<vector<Id>> saved;
        for (int j = 1; j < end; ++j) {
            if ((j - 1) % chunk == 0)
                saved.push_back(live);
            column(a, b, goal.sums[j], nullptr);
            if (live.empty())
                return "none";
        }
        Id index = 0;
        int center = -1;
        require(live.size() <= (1u << 27), "final frontier too large");
        for (Id i = 0; i < live.size(); ++i)
            for (int z = 0; z < (width % 2 ? 10 : 1); ++z)
                if (finish(live[i], z)) {
                    index = i;
                    center = z;
                }
        if (center < 0)
            return "none";

        // Revisit one chunk at a time, keeping one incoming arc per cut.
        string word(width, '0');
        auto write = [&](int j, int q) {
            int hi = std::max(int(j == 0), q - 9);
            word[j] += hi;
            word[width - 1 - j] += q - hi;
        };
        for (int i = int(saved.size()) - 1; i >= 0; --i) {
            int base = i * chunk + 1, stop = std::min(end, base + chunk);
            live = std::move(saved[i]);
            vector<vector<Id>> parents(stop - base);
            for (int j = base; j < stop; ++j)
                column(a, b, goal.sums[j], &parents[j - base]);
            for (int j = stop - 1; j >= base; --j) {
                Id link = parents[j - base].at(index);
                write(j, link % 32);
                index = link / 32;
            }
        }
        write(0, leading.at(index));
        if (width % 2)
            word[end] += center;
        return word;
    }
};
} // namespace

int main(int argc, char **argv) try {
    require(argc == 2, "decimal_reverse_path GROWTH_BITS");
    string bits = argv[1];
    require(!bits.empty() && bits.size() <= 11 && bits.find_first_not_of("01") == string::npos,
            "expected 1 to 11 bits in target-to-source order");
    string s;
    while (std::cin >> s) {
        require(s.size() <= 1000000 && s[0] != '0' && s.find_first_not_of("0123456789") == string::npos,
                "expected a positive decimal target");
        require(int(s.size()) - std::count(bits.begin(), bits.end(), '1') >= 2,
                "source must have at least two digits");
        Profile p;
        std::cout << (p.read(s, bits[0] - '0') ? Search(p, bits.substr(1)).solve() : "none") << '\n';
    }
    require(std::cin.eof(), "target read failure");
} catch (const std::exception &e) {
    std::cerr << e.what() << '\n';
    return 1;
}
