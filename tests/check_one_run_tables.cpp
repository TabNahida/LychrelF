// Build both segment recursions in one program and compare every entry.
#define main unused_forward_driver
#include "../scripts/one_run_frontiers.cpp"
#undef main
#define main unused_reverse_driver
#include "../scripts/audit_one_run_frontiers.cpp"
#undef main
#include <tuple>

int main() {
    std::size_t tables = 0, moves = 0;
    for (int b : {6, 10}) {
        prepare(b);
        Rules f(b);
        for (int span = 1; span <= max_span; ++span) {
            if (segments[span].size() != f.tables[span].size()) return 1;
            for (std::size_t code = 0; code < segments[span].size(); ++code) {
                ++tables;
                const Segment &s = segments[span][code];
                const Table &t = f.tables[span][code];
                using Entry = std::tuple<int, int, int>;
                std::vector<Entry> x, y;
                unsigned from = 0, to = 0;
                for (int q = 0; q <= 2*b-2; ++q) {
                    if (t.reach(1u<<q) != s.image[q]) return 2;
                    if (s.pull(1u<<q) != t.predecessors[q]) return 3;
                    for (Move e : t.from[q]) {
                        x.emplace_back(q, e.sum, e.code);
                        from |= 1u<<q;
                        to |= 1u<<e.sum;
                    }
                    for (Link e : s.incoming[q]) y.emplace_back(e.before, q, e.output);
                }
                std::sort(x.begin(), x.end());
                std::sort(y.begin(), y.end());
                if (x != y || from != t.inputs || to != s.last) return 4;
                if (t.reach(from) != to || s.pull(to) != from) return 5;
                moves += x.size();
            }
        }
    }
    std::cout << tables << " tables and " << moves << " transitions\n";
}
