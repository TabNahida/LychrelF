// An independent uncompressed search. No sum propagation or deferred carries.
// All rotations of a schedule are covered by testing every initial bulk digit.
#include <algorithm>
#include <bit>
#include <cstdint>
#include <iostream>
#include <string>
#include <stdexcept>
#include <unordered_map>
#include <vector>

using State = std::uint64_t;
constexpr int base = 197;

struct Search {
    int p;
    std::string bits;
    // At most six low and six high bits, then one byte per input phase.
    State initial = 0;
    std::unordered_map<State, int> index;
    std::vector<State> nodes;
    std::vector<std::vector<int>> parents;
    std::vector<bool> live;
    int low[6], high[6];
    std::size_t edge_count = 0;

    explicit Search(std::string pattern) : p(pattern.size()), bits(pattern) {
        for (int i = 0; i < p; ++i) {
            if (bits[i] == '1') {
                initial |= State(1) << (6+i);
                initial |= State(1) << (12+8*((i+1)%p));
            }
        }
        nodes.push_back(initial); // index zero is separate from all later states
        parents.emplace_back();
    }

    void visit(int u, State t, bool replay) {
        if (!replay) {
            auto [it, inserted] = index.emplace(t, nodes.size());
            if (inserted) {
                nodes.push_back(t);
                parents.emplace_back();
            }
            parents[it->second].push_back(u);
            ++edge_count;
        } else {
            int v = index.at(t);
            if (!live[v]) return;
            std::cout << "edge " << u << " " << v;
            for (int i = 0; i < p; ++i) std::cout << " " << low[i];
            for (int i = 0; i < p; ++i) std::cout << " " << high[i];
            std::cout << "\n";
        }
    }

    void digit(int u, State s, int i, int x, int y, State next, bool replay) {
        if (i == p) {
            if (x == low[0]) visit(u, next, replay);
            return;
        }
        if (i >= 6) throw std::logic_error("period exceeded");
        if (!u && !y) return;
        low[i] = x;
        high[i] = y;
        int a = x+y+((s>>i)&1);
        int h = (s>>(6+i))&1;
        int j = (i+1)%p;
        for (int H = 0; H <= 1; ++H) {
            int z = x+y+H-base*h;
            if (z < 0 || z >= base) continue;
            State t = next | (State(a/base)<<i) | (State(H)<<(6+i));
            int Y = z;
            if (bits[i] == '1') {
                t |= State(z)<<(12+8*j);
                Y = (s>>(12+8*j))&255;
            }
            digit(u, s, i+1, a%base, Y, t, replay);
        }
    }

    void expand(int u, bool replay) {
        State s = nodes[u];
        for (int x = 0; x < base; ++x)
            digit(u, s, 0, x, (s>>12)&255, 0, replay);
    }

    void run() {
        for (std::size_t u = 0; u < nodes.size(); ++u) expand(u, false);
        live.resize(nodes.size());
        std::vector<int> queue;
        std::cout << "graph " << bits << ' ' << nodes.size() << ' ' << edge_count << '\n';
        for (int d = 1; d < base-1; ++d) {
            int x = d;
            State t = 0;
            for (int i = 0; i < p; ++i) {
                int c = 2*x/base;
                t |= (State(c)<<i) | (State(c)<<(6+i));
                if (bits[(i+p-1)%p] == '1') t |= State(x)<<(12+8*i);
                x = (2*x)%(base-1);
            }
            if (x != d || !index.count(t)) continue;
            int v = index.at(t);
            std::cout << "end " << v << ' ' << d << '\n';
            live[v] = true;
            queue.push_back(v);
        }
        for (size_t i = 0; i < queue.size(); ++i) {
            for (int u : parents[queue[i]]) {
                if (!live[u]) {
                    live[u] = true;
                    queue.push_back(u);
                }
            }
        }
        for (int u : queue) expand(u, true);
        std::cout << "live " << queue.size() << std::endl;
    }
};

int main() {
    for (int p : {3, 6}) {
        for (unsigned m = 1; m < (1u<<p); ++m) {
            if (std::popcount(m) > p/2) continue;
            std::string bits;
            for (int i = 0; i < p; ++i) bits += char('0'+((m>>i)&1));
            std::string reversed(bits.rbegin(), bits.rend());
            bool canonical = true;
            for (int i = 1; i < p; ++i)
                if (reversed.substr(i)+reversed.substr(0,i) > reversed) canonical = false;
            if (canonical) Search(bits).run();
        }
    }
}
