// Find palindromes whose 13th iterate has the prescribed opposite sums.
// The same local transitions give a finite graph for inserting more pairs.
// See docs/quinary-palindromes.md for the cut equations and counting argument.
#include <algorithm>
#include <array>
#include <bit>
#include <cstdint>
#include <iostream>
#include <stdexcept>
#include <string>
#include <unordered_map>
#include <unordered_set>
#include <vector>

namespace {
using std::string;
using std::vector;
using Key = std::uint64_t;
using Wide = __uint128_t;
constexpr int b = 5, m = 13, sums = 2 * b - 1, masks = 1 << sums, initial = 16;
constexpr unsigned even = 0x155, all = masks - 1;

void require(bool ok, const char *s) {
    if (!ok)
        throw std::runtime_error(s);
}

// Four bits per addition. Bit 0 is the low carry. The high correction
// is 0 or -1 without growth, and -1..4 with growth.
int correction(int code) { return code >= 4 ? (code - 4) / 2 - 1 : -(code / 2); }

struct Move {
    int sum, code;
};
struct Rules {
    vector<Move> from[sums];
    unsigned back[masks]{}, next[masks]{};
    void build(int id) {
        const bool root = id == initial;
        const int carry = root ? 0 : id & 1, offset = root ? 0 : correction(id);
        for (int q = root; q < sums; ++q)
            for (int grow = 0; grow < 2; ++grow) {
                if (!root && grow != (id >= 4))
                    continue;
                for (int r = 0; r < 2; ++r) {
                    int low = (q + carry) % b, high = grow ? offset + r : q + b * offset + r;
                    int after = grow ? q - b * r : -r;
                    if (after < -1 || after >= (grow ? b : 1) || high < int(root) || high >= b)
                        continue;
                    int code = (grow ? 4 + 2 * (after + 1) : -2 * after) + (q + carry) / b;
                    from[q].push_back({low + high, code});
                    next[1 << q] |= 1u << (low + high);
                    back[1 << (low + high)] |= 1u << q;
                }
            }
        for (int i = 1; i < masks; ++i) {
            int j = i & (i - 1);
            back[i] = back[j] | back[i ^ j];
            next[i] = next[j] | next[i ^ j];
        }
    }
};
Rules table[initial + 1];

struct Edge {
    Key key;
    unsigned digit;
};
struct Columns {
    int state[m];
    unsigned allowed[m + 1], need;
    vector<Edge> out;
    void extend(int t, int q, Key key, unsigned possible, unsigned d) {
        if (t == m) {
            if (possible & need)
                out.push_back({key, d});
            return;
        }
        for (auto [r, c] : table[state[t]].from[q])
            if ((allowed[t + 1] >> r) & 1) {
                unsigned p = need == all ? all : table[c].next[possible];
                if (p)
                    extend(t + 1, r, key | (Key(c) << (4 * t)), p, d);
            }
    }
    // Filter by sums propagated backwards from time m, then check the
    // existence of a successor one position further towards the centre.
    void expand(Key v, bool root, int wanted, unsigned lookahead) {
        out.clear();
        need = lookahead;
        unsigned valid = allowed[m] = 1u << wanted;
        for (int i = m - 1; i >= 0 && valid; --i) {
            state[i] = root ? initial : (v >> (4 * i)) & 15;
            valid = allowed[i] = table[state[i]].back[valid];
        }
        for (unsigned mask = valid & even; mask; mask &= mask - 1) {
            int q = std::countr_zero(mask);
            extend(0, q, 0, even, q / 2);
        }
    }
};

int growth(Key k) {
    int n = 0;
    for (int t = 0; t < m; t++, k >>= 4)
        n += ((k & 15) >= 4);
    return n;
}

struct Search {
    Columns col;
    vector<vector<unsigned>> parents;
    string target;
    int wanted(int h) const { return target[h] + target[target.size() - 1 - h] - 2 * '0'; }
    // Try the empty gap or a single digit. For an odd length our
    // representative must admit a carry-free predecessor (even centre).
    string finish(int h, int odd, Key k, unsigned parent) const {
        for (int d = 0; d < (odd ? b : 1); d += 2) {
            std::int64_t v = d, p = odd ? b : 1;
            int len = odd;
            bool ok = true;
            for (int t = 0; t < m; t++) {
                int c = (k >> (4 * t)) & 15;
                std::int64_t z = v, rev = 0;
                for (int j = 0; j < len; j++) {
                    rev = rev * b + z % b;
                    z /= b;
                }
                v += rev + p * correction(c) + (c & 1);
                if (c >= 4) {
                    ++len;
                    p *= b;
                }
                if (v < 0 || v >= p) {
                    ok = false;
                    break;
                }
            }
            if (!ok)
                continue;
            require(len + 2 * h == int(target.size()), "cap length");
            vector<int> ds(len);
            for (auto &x : ds) {
                x = v % b;
                v /= b;
            }
            for (int j = 0; j < len; j++)
                if (ds[j] + ds[len - 1 - j] != wanted(h + j))
                    ok = false;
            if (!ok)
                continue;
            string left(h, '0');
            for (int j = h; j > 0; --j) {
                unsigned z = parents[j - 1][parent];
                left[j - 1] += z & 7;
                parent = z >> 3;
            }
            return left + (odd ? string(1, char('0' + d)) : "") +
                   string(left.rbegin(), left.rend());
        }
        return {};
    }
    string find() {
        int n = target.size();
        require(n >= 2 && n <= 10000 && target[0] != '0' &&
                    target.find_first_not_of("01234") == string::npos,
                "target");
        vector<Key> frontier{0}, next;
        std::unordered_set<Key> seen;
        for (int h = 0; h <= n / 2; ++h) {
            seen.clear();
            next.clear();
            parents.emplace_back();
            unsigned need = h + 1 <= (n - m - 2) / 2 ? 1u << wanted(h + 1) : all;
            for (unsigned j = 0; j < frontier.size(); ++j) {
                auto key = frontier[j];
                int middle = n - 2 * h - growth(key);
                require(middle >= 0, "short centre");
                if (h && middle <= 1) {
                    auto ans = finish(h, middle, key, j);
                    if (!ans.empty())
                        return ans;
                    continue;
                }
                col.expand(key, !h, wanted(h), need);
                for (auto [v, d] : col.out)
                    if (seen.insert(v).second) {
                        require(next.size() < 3000000, "frontier limit");
                        next.push_back(v);
                        parents.back().push_back((j << 3) | d);
                    }
            }
            frontier.swap(next);
            if (frontier.empty())
                break;
        }
        throw std::runtime_error("no seed with this target");
    }
};

string decimal(Wide x) {
    string s;
    do {
        s += char('0' + x % 10);
        x /= 10;
    } while (x);
    return string(s.rbegin(), s.rend());
}
struct Graph {
    vector<Key> keys;
    std::unordered_map<Key, int> ids;
    vector<vector<int>> incoming;
    vector<vector<unsigned>> arcs;
    int insert(Key v) {
        auto [it, added] = ids.try_emplace(v, keys.size());
        if (added) {
            require(keys.size() < 3000000, "graph limit");
            keys.push_back(v);
            arcs.emplace_back();
            incoming.emplace_back();
        }
        return it->second;
    }
    void run(Key root) {
        require((root >> (4 * m)) == 0, "root key");
        insert(root);
        Columns col;
        for (int i = 0; i < int(keys.size()); i++) {
            col.expand(keys[i], false, b - 1, 1u << (b - 1));
            for (auto [x, d] : col.out) {
                int j = insert(x);
                arcs[i].push_back(8 * j + d);
                incoming[j].push_back(i);
            }
        }
        // Only paths that can still reach the root are useful.
        vector<int> index(keys.size(), -1), live{0};
        index[0] = 0;
        for (unsigned i = 0; i < live.size(); ++i)
            for (int u : incoming[live[i]])
                if (index[u] < 0) {
                    index[u] = live.size();
                    live.push_back(u);
                }
        // Emit the subgraph, including each input digit. The verifier
        // checks the digits and the count without using the search masks.
        std::cout << live.size() << '\n';
        vector<std::pair<unsigned, unsigned>> edges;
        for (unsigned i = 0; i < live.size(); ++i) {
            std::cout << keys[live[i]];
            for (unsigned a : arcs[live[i]])
                if (index[a >> 3] >= 0) {
                    unsigned j = index[a >> 3];
                    std::cout << " " << (8 * j + (a & 7));
                    edges.emplace_back(i, j);
                }
            std::cout << '\n';
        }
        vector<Wide> x(live.size()), y(live.size());
        x[0] = 1;
        for (int t = 0; t <= 76; t++) {
            std::fill(y.begin(), y.end(), 0);
            // Row vector counting paths from vertex 0, not to vertex 0.
            for (auto [i, j] : edges) {
                require(~Wide(0) - y[j] >= x[i], "count overflow");
                y[j] += x[i];
            }
            if (t == 76) {
                for (unsigned i = 0; i < live.size(); i++) {
                    require(x[i] > 0 && x[i] <= ~Wide(0) / 2543 && y[i] <= ~Wide(0) / 1000,
                            "count size");
                    require(1000 * y[i] >= 2543 * x[i], "growth inequality");
                }
                std::cout << decimal(x[0]) << " " << decimal(y[0]) << '\n';
            }
            x.swap(y);
        }
    }
};
} // namespace
int main(int argc, char **argv) try {
    std::ios::sync_with_stdio(false);
    std::cin.tie(nullptr);
    for (int i = 0; i <= initial; i++)
        table[i].build(i);
    if (argc == 2 && string(argv[1]) == "seeds") {
        string digits;
        while (std::cin >> digits) {
            Search search;
            search.target = digits;
            std::cout << search.find() << '\n';
        }
    } else if (argc == 3 && string(argv[1]) == "graph") {
        Graph graph;
        graph.run(std::stoull(argv[2]));
    } else
        throw std::invalid_argument("expected seeds or graph ROOT");
    return 0;
} catch (const std::exception &e) {
    std::cerr << e.what() << std::endl;
    return 1;
}
