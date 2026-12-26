// Unquotiented radial cuts for returns with any number of growing blocks.
// See docs/word-exterior.md and docs/nine-word.md.
#include "paired_graph.hpp"
#include <gmpxx.h>
#include <numeric>

namespace {
using namespace paired;

// Generate the boundary patterns without assuming the growth bounds.
// A sum on an overflow is replaced by one plus its residue.
void endpoints(int b, int last) {
    require(b >= 3 && b <= 16 && last >= 3 && last <= 30, "schedule range");
    std::set<string> words;
    string s;
    auto visit = [&](auto &&self, int start, int q) -> void {
        if (int(s.size()) >= last)
            return;
        if (q + 1 >= b) {
            s.push_back('1');
            int u = 1 + q % b;
            if (u == start && s.size() >= 3) {
                string best = s;
                for (size_t i = 1; i < s.size(); i++)
                    best = std::min(best, s.substr(i) + s.substr(0, i));
                words.insert(best);
            }
            self(self, start, u);
            s.pop_back();
        }
        if (q < b) {
            s.push_back('0');
            self(self, start, 2 * q);
            if (q + 1 < b)
                self(self, start, 2 * q + 1);
            s.pop_back();
        }
    };
    for (int q = 1; q <= b; q++)
        visit(visit, q, q);
    for (const auto &bits : words)
        std::cout << bits << '\n';
}

struct Strip : Layout {
    Graph graph;
    vector<Id> stack;
    std::set<vector<Id>> accepted;
    int start;
    Word root;
    using Row = vector<vector<Move>>;
    const Row *rows[max_period];
    std::array<unsigned, max_period + 1> viable{};
    size_t probes = 0;

    Strip(const Rules &r, const string &modes, const string &carry)
        : Layout(r, flags(modes), -1, true), graph(outside, 12000000) {
        for (int i = 0; i < p; i++)
            if (modes[i] == 'L')
                mode[i] = L;
        require(carry != "-" || modes.find('L') == string::npos, "L at the outside");
        root = carry == "-" ? outside : neutral(carry);
        if (root != outside) {
            graph.ids.clear();
            graph.states.clear();
            graph.prior.clear();
            graph.add(root, missing);
        }
    }

    static string flags(string s) {
        require(s.find_first_not_of("OHL") == string::npos, "column mode");
        for (char &x : s)
            x = x == 'O' ? '0' : '1';
        return s;
    }

    void follow(int i, int q, Word key, Id parent, bool first) {
        if (i == p) {
            if (q == start)
                graph.link(graph.add(key, parent));
            return;
        }
        for (auto m : (*rows[i])[q])
            if ((!first || m.high) && (viable[i + 1] >> m.sum & 1u))
                follow(i + 1, m.sum, key | (Word(m.next) << offset[i]), parent, first);
    }

    void build() {
        for (Id id = 0; id < graph.states.size(); id++) {
            Word w = graph.states[id];
            bool first = w == outside;
            for (int i = 0; i < p; i++) {
                auto &c = col(i);
                rows[i] = &c.edges[first ? c.code(0, 0) : part(w, i)];
            }
            // If a cut uses L, the admissible input sum there is very
            // restricted. Compute all viable sums backwards around the word.
            if (root != outside) {
                viable[p] = (1u << (2 * b - 1)) - 1;
                for (int i = p - 1; i >= 0; --i) {
                    unsigned can = 0;
                    for (int q = 0; q < 2 * b - 1; q++)
                        for (auto m : (*rows[i])[q])
                            if (viable[i + 1] >> m.sum & 1u) {
                                can |= 1u << q;
                                break;
                            }
                    viable[i] = can;
                }
            } else
                viable.fill(~0u);
            for (start = int(first); start <= (first ? b : 2 * b - 2); ++start)
                if (viable[0] >> start & 1u)
                    follow(0, start, 0, id, first);
            graph.offsets.push_back(graph.links.size());
        }
    }

    void keep() {
        auto n = stack.size();
        for (size_t i = 1; i < n; i++)
            if (n % i == 0 && std::equal(stack.begin() + i, stack.end(), stack.begin()))
                return;
        vector<Id> k = stack, best = stack;
        for (size_t i = 1; i < n; i++) {
            std::rotate(k.begin(), k.begin() + 1, k.end());
            best = std::min(best, k);
        }
        accepted.insert(best);
    }

    void walk(Id u, const vector<bool> &test) {
        require(++probes < 50000000, "walk budget, no decision");
        stack.push_back(u);
        size_t n = stack.size();
        for (Id j = graph.offsets[u]; j < graph.offsets[u + 1]; j++) {
            Id v = graph.links[j];
            if (v == stack.front() && test[n])
                keep();
            if (n + 1 < test.size())
                walk(v, test);
        }
        stack.pop_back();
    }

    void cycles(int bound) {
        // Every closed walk contains a back edge of this DFS forest.
        // Its target is an actual cut, with all time coordinates intact.
        std::set<Id> heads;
        vector<unsigned char> color(graph.states.size());
        vector<std::pair<Id, Id>> path{{0, 0}};
        color[0] = 1;
        while (!path.empty()) {
            auto &[u, j] = path.back();
            if (j == graph.offsets[u + 1]) {
                color[u] = 2;
                path.pop_back();
                continue;
            }
            Id v = graph.links[j++];
            if (color[v] == 1)
                heads.insert(v);
            if (!color[v]) {
                color[v] = 1;
                path.emplace_back(v, graph.offsets[v]);
            }
        }
        vector<bool> lengths(bound + 1);
        lengths[bound] = true;
        for (int i = 1; i < bound; i++)
            for (int j = 1; i + j <= bound; j++) {
                auto m = std::lcm(i, j);
                if (int(lengths.size()) <= m)
                    lengths.resize(m + 1);
                lengths[m] = true;
            }
        for (int n = 1; n < int(lengths.size()); n++)
            if (lengths[n])
                for (int d = 1; d < n; d++)
                    if (n % d == 0)
                        lengths[d] = true;
        for (Id u : heads)
            walk(u, lengths);
    }

    void show() const {
        std::cout << "G " << graph.states.size() << ' ' << graph.links.size() << ' '
                  << accepted.size() << '\n';
        for (auto &path : accepted) {
            std::cout << path.size();
            for (Id u : path)
                print(graph.states[u], std::cout);
            std::cout << '\n';
        }
    }

    // Test a center of width zero, then one full copy of the candidate
    // word. The fixed exterior at every phase is the same in both rounds.
    bool terminal(Word w) const {
        std::int64_t x = 0, scale = 1, motif = 0;
        for (int t = 0; t < 20; ++t) {
            int i = t % 10;
            auto [a, d] = col(i).cut(part(w, i));
            std::int64_t rev = 0;
            for (std::int64_t z = x, j = 1; j < scale; j *= 9, z /= 9)
                rev = rev * 9 + z % 9;
            x += rev + a * scale + d;
            if (bits[i] == '1')
                scale *= 9;
            if (x < 0 || x >= scale)
                return false;
            if (t == 9)
                motif = x;
        }
        return x == motif * (6561 + 1);
    }

    void count_nine(int last) const {
        require(b == 9 && bits == "0001100011" && root == outside, "wrong example");
        std::set<Id> goals;
        for (Id u = 1; u < graph.states.size(); ++u)
            if (terminal(graph.states[u]))
                goals.insert(u);
        require(goals.size() == 6, "expected six candidate ends");
        for (Id u : goals) {
            std::cout << "T";
            print(graph.states[u], std::cout);
            std::cout << '\n';
        }
        auto live = graph.live(vector<Id>(goals.begin(), goals.end()));
        vector<Id> index(live.size(), missing), nodes;
        for (Id u = 0; u < live.size(); u++)
            if (live[u]) {
                index[u] = nodes.size();
                nodes.push_back(u);
            }
        require(index[0] == 0, "no initial path");
        vector<std::pair<Id, Id>> edges;
        for (Id u : nodes)
            for (Id j = graph.offsets[u]; j < graph.offsets[u + 1]; j++) {
                Id v = graph.links[j];
                if (live[v])
                    edges.emplace_back(index[u], index[v]);
            }
        std::cout << "N " << nodes.size() << ' ' << edges.size() << '\n';
        vector<vector<mpz_class>> ring(12, vector<mpz_class>(nodes.size()));
        vector<mpz_class> cur(nodes.size()), next(nodes.size());
        cur[0] = 1;
        int first = -1;
        for (int d = 0; d <= last; d++) {
            mpz_class n = 0;
            for (Id u : goals)
                n += cur[index[u]];
            std::cout << n << '\n';
            if (d >= 12 && first < 0) {
                bool ok = true;
                for (Id i = 0; i < nodes.size(); i++)
                    if (cur[i] < 2 * ring[d % 12][i]) {
                        ok = false;
                        break;
                    }
                if (ok)
                    first = d;
            }
            ring[d % 12] = cur;
            std::fill(next.begin(), next.end(), 0);
            for (auto [i, j] : edges)
                next[j] += cur[i];
            cur.swap(next);
        }
        std::cout << "B " << first << '\n';
    }
};
} // namespace

int main(int argc, char **argv) try {
    if (argc == 4 && std::string(argv[1]) == "--schedules") {
        endpoints(std::stoi(argv[2]), std::stoi(argv[3]));
        return 0;
    }
    require(argc == 1, "invalid arguments");
    int b, limit, last;
    std::string modes, c;
    std::map<int, Rules> db;
    while (std::cin >> b >> modes >> c >> limit >> last) {
        require(b >= 3 && b <= 16 && limit >= 1 && limit <= 24 && last >= 0 && last <= 5000, "job");
        auto it = db.try_emplace(b, b).first;
        Strip s(it->second, modes, c);
        s.build();
        s.cycles(limit);
        s.show();
        if (last)
            s.count_nine(last);
    }
    require(std::cin.eof(), "invalid job");
    return 0;
} catch (const std::exception &e) {
    std::cerr << e.what() << '\n';
    return 1;
}
