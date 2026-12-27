// Cross a fixed separator in a neutral decimal strip, keeping the time
// coordinates separate so 44-step schedules do not need a wide integer.
#include "paired_graph.hpp"

namespace {
using namespace paired;
using State = std::array<unsigned char, max_period>;
using Edges = vector<vector<Move>>;
using Mask = unsigned;

struct Test {
    int p;
    const Column *columns[max_period];
    State root{};
    vector<Count> levels;
    Count loops = 0, work = 0;

    Test(const Rules &r, string modes, string carries) : p(modes.size()) {
        require(p > 0 && p <= max_period && carries.size() == modes.size() &&
                    carries.find_first_not_of("01") == string::npos &&
                    modes.find_first_not_of("OHL") == string::npos,
                "bad input");
        auto start = modes.find('L');
        require(start != string::npos && std::count(modes.begin(), modes.end(), 'H') >
                                             std::count(modes.begin(), modes.end(), 'L'),
                "bad slope");
        for (int i = 0; i < p; i++) {
            int j = (start + i) % p;
            columns[i] = &r.columns[modes[j] == 'L' ? L : (modes[j] == 'H' ? H : O)];
            root[i] = columns[i]->neutral(carries[j] - '0');
        }
    }

    // No identification of states. Any further cycle, even at another
    // label on the original loop, would prevent exhaustion.
    void visit(const State &v, int depth) {
        require(depth < 128 && ++work <= 1000000000ULL, "budget, no conclusion");
        if (int(levels.size()) <= depth)
            levels.push_back(0);
        ++levels[depth];
        const Edges *table[max_period];
        for (int i = 0; i < p; i++)
            table[i] = &columns[i]->edges[v[i]];
        int source = -1;
        for (int q = 0; q < 19; q++)
            if (!(*table[0])[q].empty()) {
                require(source < 0, "nonunique demand");
                source = q;
            }
        if (source < 0)
            return;
        Mask reach[max_period + 1];
        reach[p] = 1u << source;
        for (int i = p - 1; i >= 0; i--) {
            Mask a = 0;
            for (int q = 0; q < 19; q++)
                for (auto e : (*table[i])[q])
                    if (reach[i + 1] >> e.sum & 1)
                        a |= 1u << q;
            if (!a)
                return;
            reach[i] = a;
        }
        State next{};
        auto emit = [&](auto &&self, int i, int q) -> void {
            if (i == p) {
                if (!depth && next == root)
                    ++loops;
                else
                    visit(next, depth + 1);
                return;
            }
            for (auto e : (*table[i])[q])
                if (reach[i + 1] >> e.sum & 1) {
                    next[i] = e.next;
                    self(self, i + 1, e.sum);
                }
        };
        emit(emit, 0, source);
    }
};
} // namespace
int main() try {
    Rules rules(10);
    string pattern, carry;
    while (std::cin >> pattern) {
        require(bool(std::cin >> carry), "missing carry");
        Test t(rules, pattern, carry);
        t.visit(t.root, 0);
        require(t.loops == 1, "neutral label");
        std::cout << pattern << " " << carry;
        for (auto n : t.levels)
            std::cout << " " << n;
        std::cout << std::endl;
    }
    require(std::cin.eof(), "invalid input");
    return 0;
} catch (const std::exception &e) {
    std::cerr << e.what() << '\n';
    return 1;
}
