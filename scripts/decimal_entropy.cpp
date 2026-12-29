// Determinize a neutral decimal strip. A state is the exact set of
// possible vectors after reading a carry history, modulo complement.
// The first sum is required to stay different from nine throughout.
// Python reconstructs every transition using a separate trie algorithm.
#include <algorithm>
#include <array>
#include <cstdint>
#include <iostream>
#include <limits>
#include <stdexcept>
#include <string>
#include <unordered_map>
#include <vector>

using namespace std;
namespace {
using Code = uint32_t;
using Big = uint64_t;
using Sub = vector<Code>;
using Pair = array<int, 2>;
using Layer = vector<Sub>;
constexpr Code missing = numeric_limits<Code>::max();
constexpr char word[] = "10101001010100101000100010101001001110000111000110000";

void require(bool ok, const char *msg) {
    if (!ok)
        throw runtime_error(msg);
}
Big digest(const Sub &v) {
    Big m = v.size() * 123456789;
    for (auto i : v)
        m = 2850294323162593927ull * m + i;
    return m;
}

struct Table {
    int k;
    Code n;
    using Edge = array<Code, 2>;
    vector<array<Edge, 2>> moves;
    explicit Table(int width) : k(width), n(1) {
        require(1 <= k && k <= 4, "column count");
        for (int i = 0; i < k; i++)
            n *= 19;
        moves.resize(n);
        for (Code x = 0; x < n; ++x) {
            if (x % 19 >= 9)
                continue;
            // Store the outer pair first, at the low end of a base-19 code.
            // In the canonical orientation the incoming low carry is 1
            // and the high offset is 0 on flats or 9 on growth.
            int a[4], low[4], hi[5] = {9};
            Code y = x;
            int c = 1;
            for (int i = 0; i < k; i++) {
                a[i] = y % 19;
                y /= 19;
                low[i] = (a[i] + c) % 10;
                c = (a[i] + c) / 10;
            }
            for (int bit = 0; bit < 2; bit++) {
                c = bit;
                for (int i = k - 1; i >= 0; --i) {
                    hi[i + 1] = (a[i] + c) % 10;
                    c = (a[i] + c) / 10;
                }
                require(!c, "bad root");
                for (int g = 0; g < 2; g++) {
                    Code z = 0;
                    for (int i = k - 1; i >= 0; --i)
                        z = z * 19 + hi[i + 1 - g] + low[i];
                    // Codes >= n select a change of orientation. Complement
                    // every base-19 digit before storing the next vector.
                    Code out = z % 19 == 9 ? missing : z % 19 < 9 ? z : 2 * n - 1 - z;
                    moves[x][g][bit] = out;
                }
            }
        }
    }
};

struct Build {
    Table table;
    size_t maxSum;
    vector<Code> seen;
    Code step = 0;
    explicit Build(int w, Big maxSum) : table(w), maxSum(maxSum), seen(2 * table.n) {}
    bool closed = false;
    Layer layer(const Layer &u, int g, const Layer *previous) {
        Layer v;
        vector<Pair> arcs;
        unordered_multimap<Big, int> index;
        Big count = 0;
        array<Sub, 2> dest;
        for (const auto &s : u) {
            ++step;
            require(step, "too many subsets");
            for (auto &a : dest)
                a.clear();
            for (Code y : s)
                for (Code z : table.moves[y][g]) {
                    if (z == missing || seen[z] == step)
                        continue;
                    seen[z] = step;
                    if (z >= table.n)
                        dest[1].push_back(z - table.n);
                    else
                        dest[0].push_back(z);
                }
            Pair arc = {-1, -1};
            for (int j = 0; j < 2; j++)
                if (!dest[j].empty()) {
                    Sub &a = dest[j];
                    sort(a.begin(), a.end());
                    Big key = digest(a);
                    auto range = index.equal_range(key);
                    for (auto i = range.first; i != range.second; i++)
                        if (v[i->second] == a) {
                            arc[j] = i->second;
                            break;
                        }
                    if (arc[j] < 0) {
                        arc[j] = v.size();
                        index.emplace(key, v.size());
                        count += a.size();
                        require(count <= maxSum, "layer cap");
                        v.push_back(a);
                    }
                }
            arcs.push_back(arc);
        }
        require(!v.empty(), "no paths");
        // Assign vertices by the first edge reaching them. At closure
        // restore the numbering at the beginning of the repeated block.
        if (previous && previous->size() == v.size()) {
            vector<int> r(v.size(), -1);
            size_t found = 0;
            for (const auto &s : *previous) {
                auto range = index.equal_range(digest(s));
                for (auto i = range.first; i != range.second; ++i)
                    if (v[i->second] == s) {
                        r[i->second] = int(found++);
                        break;
                    }
            }
            if (found == v.size()) {
                closed = true;
                for (auto &a : arcs)
                    for (auto &j : a)
                        if (j >= 0)
                            j = r[j];
            }
        }
        cout << u.size() << ' ' << v.size() << ' ' << count;
        for (const auto &a : arcs)
            cout << ' ' << a[0] << ' ' << a[1];
        cout << '\n';
        return v;
    }
    void run() {
        ios::sync_with_stdio(false);
        Layer u(1);
        for (Code x = 0; x < table.n; x++)
            if (x % 19 < 9)
                u[0].push_back(x);
        for (int k = 0; k < 8; k++) {
            const Layer prev = u;
            for (size_t i = 0; i < sizeof(word) - 1; ++i)
                u = layer(u, word[i] - '0', i + 2 == sizeof(word) ? &prev : nullptr);
            if (closed)
                return;
        }
        throw runtime_error("no stabilization");
    }
};
} // namespace
int main(int argc, char **argv) try {
    require(argc == 2 || argc == 3, "decimal_entropy COLUMNS [CAP]");
    Build(stoi(argv[1]), argc == 3 ? stoull(argv[2]) : 50000000).run();
} catch (const exception &e) {
    cerr << e.what() << "\n";
    return 1;
}
