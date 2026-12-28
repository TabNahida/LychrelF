// Enumerate decimal centers compatible with a twelve-step exterior.
// In --cap mode also compare the extra sums required as width grows.
// The CPU represents each center as a whole integer with a known width.
// Above 33 input digits in a round, and for an independent replay of every reported hit,
// compute the additions digit by digit.
#include <algorithm>
#include <array>
#include <chrono>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <map>
#include <stdexcept>
#include <string>
#include <utility>
#include <vector>
#include <omp.h>
namespace {
using namespace std;
using Wide = uint64_t;
using Big = __uint128_t;
constexpr int maxWidth = 30, maxRounds = 12;
void require(bool ok, const char *message) {
    if (!ok)
        throw runtime_error(message);
}
struct Path {
    int name, group, start, end;
    array<int, 12> code;
};
int offset(int u) { return u < 4 ? -(u / 2) : u / 2 - 3; }
struct Hit {
    int tag;
    Wide code;
    int rounds;
    auto operator<=>(const Hit &) const = default;
};
struct Counts {
    array<Wide, maxRounds + 1> count{};
    vector<Hit> hits;
};
struct Test {
    array<unsigned short, 10000> flip{};
    Big ten[39];
    Wide size[maxWidth / 2 + 1];
    vector<Path> paths;
    vector<pair<int, Wide>> prefixes;
    int depth, cap = 0;
    Test(int k, const char *file) : depth(k) {
        for (int i = 0; i < 10000; i++)
            flip[i] = i % 10 * 1000 + i / 10 % 10 * 100 + i / 100 % 10 * 10 + i / 1000;
        ten[0] = 1;
        for (int i = 1; i <= 38; i++)
            ten[i] = 10 * ten[i - 1];
        size[0] = 1;
        for (int i = 1; i <= maxWidth / 2; i++)
            size[i] = 19 * size[i - 1];
        map<int, int> index;
        Path p{};
        while (cin >> p.name) {
            require(bool(cin >> p.group), "group");
            require(index.emplace(p.name, paths.size()).second, "row order");
            int gains = 0;
            for (auto &u : p.code) {
                require(bool(cin >> u) && 0 <= u && u < 26, "offset");
                gains += u >= 4;
            }
            require(gains == 3 && (paths.empty() || paths.back().group <= p.group), "row");
            paths.push_back(p);
        }
        require(cin.eof() && !paths.empty(), "rows");
        for (int a = 0; a < int(paths.size());) {
            int b = a;
            while (b < int(paths.size()) && paths[b].group == paths[a].group)
                b++;
            for (int i = a; i < b; i++) {
                paths[i].start = a;
                paths[i].end = b;
                for (int j = a; j < i; j++) {
                    auto &x = paths[i].code, &y = paths[j].code;
                    int t = 0;
                    while (t < 12 && x[t] == y[t])
                        ++t;
                    require(t < 12 && ((x[t] ^ y[t]) & 1) == 0 && ((x[t] < 4) == (y[t] < 4)) &&
                                abs(offset(x[t]) - offset(y[t])) == (x[t] < 4 ? 1 : 10),
                            "ambiguous row");
                }
            }
            a = b;
        }
        if (!k) {
            for (int i = 0; i < int(paths.size()); i++)
                prefixes.emplace_back(i, 0);
        } else {
            ifstream fin(file);
            require(fin.good(), "prefix file");
            int tag, count;
            while (fin >> tag) {
                require(bool(fin >> count) && count > 0, "prefix size");
                for (int j = 0; j < count; j++) {
                    Wide u, x = 0;
                    require(bool(fin >> u) && u < size[k], "prefix code");
                    for (int i = 0; i < k; i++) {
                        x = x * 19 + u % 19;
                        u /= 19;
                    }
                    prefixes.emplace_back(index.at(tag), x);
                }
            }
            require(fin.eof() && !prefixes.empty(), "incomplete prefixes");
            sort(prefixes.begin(), prefixes.end());
            require(adjacent_find(prefixes.begin(), prefixes.end()) == prefixes.end(),
                    "duplicate prefix");
        }
    }
    template <class Int> Int reverse(Int x, int n) const {
        Int y = 0;
        while (n >= 4) {
            y = y * 10000 + flip[x % 10000];
            x /= 10000;
            n -= 4;
        }
        while (n) {
            y = y * 10 + x % 10;
            x /= 10;
            --n;
        }
        return y;
    }
    // x is the input plus its fixed-width reverse at the first addition.
    // Unsigned subtraction wraps a negative output above the accepted range.
    template <class Int, bool moving>
    bool attempt(Int x, int n, const Path &path, Big &result, Big &image) const {
        // After twelve additions the width rises by three. For n<=15
        // the pair sum is below 2*10^18 and 64 bits suffice. For n<=33
        // the corresponding bound is 2*10^36 in 128 bits.
        Int b = ten[n];
        for (int u : path.code) {
            x += b * Int(offset(u)) + (u & 1);
            if (u >= 4) {
                b *= 10;
                ++n;
            }
            if (x >= b)
                return false;
            if constexpr (moving)
                image = x;
            x += reverse(x, n);
        }
        result = x;
        return true;
    }
    using Word = array<int, maxWidth + 3 * maxRounds>;
    bool slow(Word &w, int n, const Path &p) const {
        Word aux{};
        for (int j = 0; j < 12; j++) {
            auto &a = j % 2 ? aux : w;
            auto &b = j % 2 ? w : aux;
            int u = p.code[j], c = u & 1;
            for (int i = 0; i < n; i++) {
                int digit = a[i] + a[n - i - 1] + c;
                b[i] = digit % 10;
                c = digit / 10;
            }
            c += offset(u);
            if (c < 0 || c > (u >= 4 ? 9 : 0))
                return false;
            if (u >= 4)
                b[n++] = c;
        }
        return true;
    }
    int replay(Wide code, int n, int row) const {
        Word a{};
        for (int j = 0; j < n / 2; j++) {
            int q = code % 19;
            code /= 19;
            a[j] = max(0, q - 9);
            a[n - j - 1] = min(9, q);
        }
        if (n % 2)
            a[n / 2] = code;
        const Path &p = paths[row];
        if (!slow(a, n, p))
            return 0;
        for (int r = 1; r < maxRounds; r++) {
            bool ok = false;
            for (int j = p.start; j < p.end; j++) {
                auto b = a;
                if (slow(b, n + 3 * r, paths[j])) {
                    if (cap) {
                        int w = n + 3 * r;
                        for (int h = 0; 2 * h < w - cap; h++)
                            if (a[h] + a[w - 1 - h] != b[h] + b[w + 2 - h])
                                return r;
                    }
                    ok = true;
                    a = b;
                    break;
                }
            }
            if (!ok)
                return r;
        }
        return maxRounds;
    }
    template <bool moving> int check(Big pair, int m, int row, Wide code) const {
        const Path &p = paths[row];
        int r = 0;
        Big last = 0, image = 0;
        for (int n = m; r < maxRounds; n += 3) {
            if (n > 33)
                return replay(code, m, row);
            int end = r ? p.end : row + 1;
            int i = r ? p.start : row;
            for (; i < end; i++) {
                bool ok = n <= 15 ? attempt<Wide, moving>(pair, n, paths[i], pair, image)
                                  : attempt<Big, moving>(pair, n, paths[i], pair, image);
                if (ok)
                    break;
            }
            if (i == end)
                break;
            if constexpr (moving) {
                for (int j = 0; 2 * j < n - cap; j++) {
                    auto sum = [&](Big v, int width) {
                        return v / ten[j] % 10 + v / ten[width - 1 - j] % 10;
                    };
                    if (sum(last, n) != sum(image, n + 3))
                        return r;
                }
                last = image;
            }
            ++r;
        }
        return r;
    }

    Big sum(Wide code, int start, int end, int width, bool center) const {
        Big x = 0;
        for (int i = start; i < end; i++) {
            x += Big(code % 19) * (ten[i] + ten[width - 1 - i]);
            code /= 19;
        }
        if (center)
            x += 2 * code * ten[end];
        return x;
    }
    void run(int m, int threshold) {
        auto start = chrono::steady_clock::now();
        require(!depth || 2 * depth + 2 <= m, "middle width");
        require(!cap || (15 <= m && m <= cap && cap <= m + 1), "cap or parity");
        Wide rest = size[m / 2 - depth] * (m % 2 ? 10 : 1);
        require(prefixes.size() <= size_t(INT32_MAX) && prefixes.size() <= UINT64_MAX / rest,
                "search too large");
        constexpr int tile = 131072;
        vector<Big> values(tile);
        vector<Counts> locals(omp_get_max_threads());
        for (Wide base = 0; base < rest; base += tile) {
            int n = min<Wide>(tile, rest - base);
            for (int j = 0; j < n; ++j)
                values[j] = sum(base + j, depth, m / 2, m, m % 2);
#pragma omp parallel for schedule(dynamic, 32)
            for (int i = 0; i < int(prefixes.size()); i++) {
                auto [row, outer] = prefixes[i];
                Big add = sum(outer, 0, depth, m, false);
                auto &local = locals[omp_get_thread_num()];
                for (int j = 0; j < n; ++j) {
                    Wide code = outer + (base + j) * size[depth];
                    int r = cap ? check<true>(values[j] + add, m, row, code)
                                : check<false>(values[j] + add, m, row, code);
                    ++local.count[r];
                    if (r >= threshold)
                        local.hits.push_back({row, code, r});
                }
            }
        }
        Counts total;
        for (auto &piece : locals) {
            total.hits.insert(total.hits.end(), piece.hits.begin(), piece.hits.end());
            for (int i = 0; i <= maxRounds; i++)
                total.count[i] += piece.count[i];
        }
        for (int i = maxRounds; i > 0; --i)
            total.count[i - 1] += total.count[i];
        require(total.count[0] == prefixes.size() * rest &&
                    total.count[threshold] == total.hits.size(),
                "totals");
        sort(total.hits.begin(), total.hits.end());
        for (auto [row, code, r] : total.hits) {
            require(replay(code, m, row) == r, "digit check");
            cout << "F " << m << " " << paths[row].name << " " << code << " " << r << "\n";
        }
        cout << "D " << m << " " << total.count[0];
        for (int r = 2; r <= maxRounds; r++)
            cout << " " << total.count[r];
        cout << endl;
        cerr << m << " " << total.count[0] << " " << total.hits.size() << " "
             << chrono::duration<double>(chrono::steady_clock::now() - start).count() << endl;
    }
};
} // namespace
int main(int argc, char **argv) try {
    require(argc == 6 || argc == 8, "decimal_fixed MIN MAX FROM_ROUND DEPTH FILE [--cap M]");
    int lo = stoi(argv[1]), hi = stoi(argv[2]), k = stoi(argv[3]), d = stoi(argv[4]);
    require(0 <= d && d <= 14 && 2 <= k && k <= maxRounds && 0 <= lo && lo <= hi && hi <= maxWidth,
            "options");
    Test solver(d, argv[5]);
    if (argc == 8) {
        require(string(argv[6]) == "--cap" && stoi(argv[7]) > 0, "gap cap");
        solver.cap = stoi(argv[7]);
    }
    for (int m = lo; m <= hi; m++)
        solver.run(m, k);
    cout.flush();
    require(bool(cout), "write");
} catch (const exception &e) {
    cerr << e.what() << endl;
    return 1;
}
