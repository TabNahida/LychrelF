// Carry-based independent audit for docs/paired-periods.md. C++20.
// All cuts are stored individually. There is no quotient by time rotation.
#include <algorithm>
#include <array>
#include <bit>
#include <cstdint>
#include <iostream>
#include <set>
#include <stdexcept>
#include <string>
#include <unordered_map>
#include <unordered_set>
#include <utility>
#include <vector>

namespace audit {
using Key = __uint128_t;
using Count = std::uint64_t;
struct Hash {
    std::size_t operator()(Key x) const {
        Count v = Count(x) * 0x9e3779b97f4a7c15ULL ^ Count(x >> 64) * 0xbf58476d1ce4e5b9ULL;
        return v ^ (v >> 29);
    }
};
constexpr int max_p = 30;
constexpr int max_sum = 31;
constexpr int max_codes = 34;
constexpr int root_code = max_codes;
struct Move {
    int out, code;
};
struct Column {
    std::array<std::vector<Move>, max_sum> choices;
};

// The leading column may acquire a new digit. At such a step hold
// its output over for one layer, using the signed offset z.
struct Exterior {
    int b, p, half, positions[max_p], masks[max_p];
    std::string bits;
    std::array<std::array<Column, max_codes+1>, 2> columns;
    const Column *rows[max_p];
    int q0;
    std::vector<Key> targets;
    std::set<std::string> accepted;

    explicit Exterior(int base) : b(base) {
        for (int flag : {0, 1}) {
            for (int old = 0; old <= root_code; ++old) {
                bool root = old == root_code;
                if (!root && old >= (flag ? 2*b+2 : 4)) continue;
                int c = root ? 0 : old & 1;
                int z = root ? 0 : (old >> 1) - flag;
                for (int q = 0; q <= 2*b-2; ++q) {
                    int C = (q+c)/b, low = (q+c)%b;
                    for (int bit = 0; bit < 2; ++bit) {
                        int high = flag ? z+bit : q+bit-b*z;
                        int deferred = flag ? q-b*bit+1 : bit;
                        if (high < int(root) || high >= b || deferred < 0 || deferred > b)
                            continue;
                        columns[flag][old].choices[q].push_back({low+high, C+2*deferred});
                    }
                }
            }
        }
    }

    void set_pattern(const std::string& schedule) {
        bits = schedule;
        p = int(bits.size());
        half = std::count(bits.begin(), bits.end(), '1')/2;
        int n = 0;
        for (int i = 0; i < p; ++i) {
            positions[i] = n;
            int width = bits[i] == '1' ? 1+std::bit_width(unsigned(b)) : 2;
            masks[i] = (1 << width)-1;
            n += width;
        }
        if (n >= 128) throw std::runtime_error("exterior cut too long");
    }

    void extend(int i, int q, Key partial) {
        if (i == p) {
            if (q == q0) targets.push_back(partial);
            return;
        }
        for (auto m : rows[i]->choices[q])
            extend(i+1, m.out, partial | (Key(m.code) << positions[i]));
    }

    void expand(Key state, bool root) {
        targets.clear();
        for (int i = 0; i < p; ++i) {
            int idx = root ? root_code : int((state >> positions[i]) & masks[i]);
            rows[i] = &columns[bits[i]-'0'][idx];
        }
        for (q0 = root ? 1 : 0; q0 <= (root ? b : 2*b-2); ++q0)
            extend(0, q0, 0);
    }

    // The first pair determines a closed walk of sums. The last bit is
    // one. Keep the lexicographically least cyclic rotation.
    void visit(int start, int q, int left, int g, std::string& word) {
        if (g <= 0 || g > left) return;
        if (left == 1) {
            if (q < b-1 || 1+q%b != start) return;
            std::string s = word+"1", best = s;
            for (std::size_t i = 1; i < s.size(); ++i)
                best = std::min(best, s.substr(i)+s.substr(0,i));
            accepted.insert(best);
            return;
        }
        if (q < b) {
            word.push_back('0');
            visit(start, 2*q, left-1, g, word);
            if (q < b-1) visit(start, 2*q+1, left-1, g, word);
            word.pop_back();
        }
        if (q >= b-1 && g > 1) {
            word.push_back('1');
            visit(start, 1+q%b, left-1, g-1, word);
            word.pop_back();
        }
    }

    std::string neutral(Key u) const {
        std::string out;
        for (int i = 0; i < p; ++i) {
            int old = int((u >> positions[i]) & masks[i]);
            int c = old & 1;
            if (old/2 != (bits[i] == '1' ? b*c : 1-c))
                throw std::runtime_error("nonneutral loop");
            out.push_back('0'+c);
        }
        return out;
    }

    // Full BFS in the actual cut graph, then inspect every closed
    // walk of the required length, starting at a least-index vertex.
    std::pair<Count, Count> graph() {
        std::vector<Key> states{~Key(0)};
        std::unordered_map<Key, unsigned, Hash> index;
        std::vector<unsigned> depth{0}, offsets{0}, adj;
        std::vector<unsigned> indegree{0};
        for (unsigned i = 0; i < states.size(); ++i) {
            expand(states[i], !i);
            if (!i && targets.empty()) throw std::runtime_error("empty schedule");
            for (auto k : targets) {
                auto [it, fresh] = index.try_emplace(k, states.size());
                if (fresh) {
                    states.push_back(k);
                    indegree.push_back(0);
                    depth.push_back(depth[i]+1);
                }
                ++indegree[it->second];
                adj.push_back(it->second);
            }
            if (states.size() > 35000000 || adj.size() > 100000000)
                throw std::runtime_error("exterior limit, no decision");
            offsets.push_back(adj.size());
        }
        std::vector<unsigned> gone{0};
        for (std::size_t i = 0; i < gone.size(); ++i)
            for (auto k = offsets[gone[i]]; k < offsets[gone[i]+1]; ++k)
                if (!--indegree[adj[k]]) gone.push_back(adj[k]);

        for (unsigned start = 1; start < states.size(); ++start) {
            if (!indegree[start]) continue;
            unsigned closed = 0;
            auto test = [&](auto &&dfs, unsigned x, int steps, bool moved) -> void {
                if (steps == 0) {
                    if (x == start) {
                        if (moved || ++closed != 1)
                            throw std::runtime_error("multiple or moving return");
                    }
                    return;
                }
                for (unsigned k = offsets[x]; k < offsets[x+1]; ++k)
                    if (adj[k] >= start) dfs(dfs, adj[k], steps-1, moved || adj[k] != start);
            };
            test(test, start, half, false);
            if (closed) {
                std::cout << "N " << b << ' ' << bits << ' ' << neutral(states[start])
                          << ' ' << depth[start] << '\n';
            }
        }
        return {states.size(), adj.size()};
    }

    void run(int last) {
        for (int period = 3; period <= last; ++period)
            for (int g = 2; g <= period*(b < 5 ? 2 : 1)/(b < 5 ? 3 : 2); g += 2) {
                if (int(std::bit_width(unsigned(b)))*g < period) continue;
                accepted.clear();
                std::string word;
                for (int q = 1; q <= b; ++q) visit(q, q, period, g, word);
                Count vertices = 0, edges = 0;
                for (const auto& s : accepted) {
                    set_pattern(s);
                    auto [v, e] = graph();
                    vertices += v;
                    edges += e;
                }
                std::cout << "E " << b << ' ' << period << ' ' << g << ' ' << accepted.size()
                          << ' ' << vertices << ' ' << edges << std::endl;
            }
    }
};


// A temporal group starts with a contraction at the low end. Its
// first input sum is forced, so choices for neighboring groups can
// be joined on that sum. The center check uses actual carry bits.
struct Group {
    int source, final_sum = -1;
    unsigned viable = 0;
    std::array<std::vector<unsigned>, max_sum> transitions;
};

struct Center {
    int b, p, ng = 0, mode[max_p], pos[max_p+1], width[max_p], first[max_p+1];
    std::array<std::unordered_map<unsigned, Group>, max_p> rules;
    Key root = 0;
    int block_width(int j) const { return pos[first[j+1]] - pos[first[j]]; }
    unsigned block(Key w, int j) const {
        return unsigned(w >> pos[first[j]]) & ((1u << block_width(j))-1);
    }

    Center(int base, const std::string& bits, const std::string& c, int odd)
        : b(base), p(bits.size()) {
        if (int(c.size()) != p || (odd != 0 && odd != 1))
            throw std::invalid_argument("invalid centered input");
        int m[max_p], anchor = -1;
        for (int i = 0; i < p; ++i) {
            m[i] = odd + 2*(bits[i]-'0');
            odd ^= bits[i]-'0';
            if (anchor < 0 && m[i] == 3) anchor = i;
        }
        if (anchor < 0 || odd != m[0]%2) throw std::invalid_argument("parity");
        pos[0] = 0;
        for (int i = 0; i < p; ++i) {
            int t = (anchor+i)%p;
            mode[i] = m[t];
            if (mode[i] == 3) first[ng++] = i;
            width[i] = mode[i] < 2 ? 2 : 1+std::bit_width(unsigned(b));
            pos[i+1] = pos[i]+width[i];
            if (pos[i+1] > 128) throw std::runtime_error("center cut too long");
            int a = c[t]-'0';
            int code = mode[i] < 2 ? a+2*(1-a) : (mode[i] == 2 ? a : 1-a)*(1+2*b);
            root |= Key(code) << pos[i];
        }
        first[ng] = p;
        for (int j = 0; j < ng; ++j)
            if (block_width(j) >= 32) throw std::runtime_error("center segment too long");
    }

    const Group& group(int j, unsigned packed) {
        auto [it, fresh] = rules[j].try_emplace(packed);
        Group& out = it->second;
        if (!fresh) return out;
        int start = first[j], end = first[j+1];
        auto get = [&](int i) {
            return int((packed >> (pos[i]-pos[start])) & ((1u << width[i])-1));
        };
        int h = get(start) & 1, z = get(start)/2 - 1;
        out.source = z == -1 || z == b-1 ? b-1 : z+b*h;
        if (out.source%2 == 0 && out.source == z+b*h) {
            bool fits = true;
            int digit = 0;
            for (int i = start+1; i < end; ++i) {
                int a = get(i) & 1, val = get(i)/2;
                if (mode[i] == 0) fits &= a == val;
                if (mode[i] == 2) digit = val-1+a;
                if (mode[i] == 1) digit = 2*digit+a-b*val;
                if (digit < 0 || digit >= b) { fits = false; break; }
            }
            if (fits) {
                out.final_sum = 2*digit;
                out.viable |= 1u << out.final_sum;
            }
        }

        auto extend = [&](auto &&dfs, int i, int q, unsigned next) -> void {
            if (i == end) {
                out.transitions[q].push_back(next);
                out.viable |= 1u << q;
                return;
            }
            int a = get(i)&1, val = get(i)/2;
            auto put = [&](int x, int y, int code) {
                if (y >= 0 && y < b)
                    dfs(dfs, i+1, x+y, next | (unsigned(code) << (pos[i]-pos[start])));
            };
            if (mode[i] == 3) {
                int C = (q+1-val)/b;
                for (int H : {0, 1})
                    for (int x = 0; x < b; ++x)
                        put(x, q+H-b*a, H+2*(x-C+1));
            } else {
                int C = (q+a)/b, x = (q+a)%b;
                if (mode[i] == 2) {
                    for (int bit : {0, 1}) {
                        int Z = q-b*bit;
                        if (Z >= -1 && Z < b) put(x, val-1+bit, C+2*(Z+1));
                    }
                } else {
                    for (int H : {0, 1}) put(x, q+H-b*val, C+2*H);
                }
            }
        };
        extend(extend, start, out.source, 0);
        return out;
    }

    struct Option { unsigned word; int source; unsigned viable; };
    std::vector<Option> choices[max_p];

    void run(const std::string& bits, const std::string& c, int odd, bool exhaust) {
        std::unordered_set<Key, Hash> seen{root};
        std::vector<Key> current{root}, following;
        std::vector<std::pair<Count,Count>> levels;
        Count edges = 0;
        bool done = false;
        while (!current.empty()) {
            following.clear();
            Count caps = 0;
            for (Key w : current) {
                const Group* table[max_p];
                for (int j = 0; j < ng; ++j) table[j] = &group(j, block(w,j));
                bool finished = true, viable = true;
                for (int j = 0; j < ng; ++j) {
                    int target = table[(j+1)%ng]->source;
                    finished &= table[j]->final_sum == target;
                    viable &= !table[j]->transitions[target].empty();
                }
                caps += finished;
                if (!viable || (caps && !exhaust)) continue;
                for (int j = 0; j < ng; ++j) {
                    auto& dst = choices[j];
                    dst.clear();
                    for (unsigned u : table[j]->transitions[table[(j+1)%ng]->source]) {
                        const Group& r = group(j,u);
                        if (r.viable) dst.push_back({u, r.source, r.viable});
                    }
                    if (dst.empty()) { viable = false; break; }
                }
                if (!viable) continue;
                auto extend = [&](auto &&dfs, int j, Key k, int start, unsigned filter) -> void {
                    if (j == ng) {
                        if (filter >> start & 1) {
                            ++edges;
                            if (seen.insert(k).second) following.push_back(k);
                        }
                        return;
                    }
                    for (auto v : choices[j])
                        if (filter >> v.source & 1)
                            dfs(dfs, j+1, k | (Key(v.word) << pos[first[j]]),
                                j ? start : v.source, v.viable);
                };
                extend(extend, 0, 0, 0, ~0u);
                if (seen.size() > 5000000) throw std::runtime_error("center limit, no decision");
            }
            levels.emplace_back(current.size(), caps);
            if (!exhaust && caps) { done = true; break; }
            current.swap(following);
        }
        std::cout << "C " << b << ' ' << bits << ' ' << c << ' ' << odd << ' '
                  << (done ? 0 : edges);
        for (auto [v,n] : levels) std::cout << ' ' << v << ' ' << n;
        std::cout << std::endl;
    }
};
}  // namespace audit

int main() try {
    char task;
    int b;
    while (std::cin >> task >> b) {
        if (b < 3 || b > 16) throw std::invalid_argument("base");
        if (task == 'E') {
            int last;
            if (!(std::cin >> last) || last < 3 || last > audit::max_p)
                throw std::invalid_argument("period");
            audit::Exterior(b).run(last);
        } else if (task == 'C') {
            std::string bits, c;
            int odd, exhaust;
            if (!(std::cin >> bits >> c >> odd >> exhaust) ||
                bits.size() > audit::max_p || bits.find_first_not_of("01") != std::string::npos ||
                c.find_first_not_of("01") != std::string::npos)
                throw std::invalid_argument("center");
            audit::Center(b,bits,c,odd).run(bits,c,odd,exhaust);
        } else throw std::invalid_argument("job");
    }
    return 0;
} catch (const std::exception& e) {
    std::cerr << e.what() << '\n';
    return 1;
}
