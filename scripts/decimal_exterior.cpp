// Unfiltered last layer and arbitrary-width centers in decimal.
// See docs/decimal-exterior.md. Preceding layers run on the GPU.
#include "exterior_middle.hpp"
#include <unordered_set>

namespace {
using namespace middle;
struct Check : Automaton {
    Total work = 0, raw = 0, open = 0;
    unordered_set<string> visited;
    vector<string> pending;
    void enqueue(const string &w) {
        // These pairs have no short center. The only possible
        // continuation in the 30-state automaton repeats the pair.
        // Removing a pair of digits forever is impossible.
        for (size_t i = 1; i < w.size(); ++i) {
            int a = w[i - 1], b = w[i];
            if ((a == 25 && b <= 1) || (a == 4 && b >= 2 && b <= 3))
                return;
        }
        if (visited.insert(w).second) {
            require(visited.size() <= 2000000, "center graph limit, no decision");
            pending.push_back(w);
        }
    }

    // Enumerate all closed walks, even when their output has no next
    // pair. A real center can be shorter than two digits at this cut.
    // For center searches drop closure and prune only prefixes that
    // cannot occur even in the 30-state overapproximation.
    template <bool closed, class F> void rows(const string &w, F accept) {
        States suffix;
        string child(w.size(), '\0');
        for (Mask b = left(w, sums, suffix); b; b &= b - 1) {
            int first = countr_zero(b);
            if constexpr (closed) {
                Mask m = left(w, 1u << first, suffix);
                if (!(m >> first & 1))
                    continue;
            }
            auto visit = [&](auto &&self, size_t i, int q, Mask alive) -> void {
                if (i == w.size()) {
                    accept(child);
                    return;
                }
                require(++work <= 5000000000ull, "path limit, no decision");
                for (auto [r, u] : arc[int(w[i])][q]) {
                    if (!(suffix[i + 1] >> r & 1))
                        continue;
                    Mask next = closed ? all : step(dest[int(u)], alive);
                    if (next) {
                        child[i] = u;
                        self(self, i + 1, r, next);
                    }
                }
            };
            visit(visit, 0, first, all);
        }
    }
    void exterior(const string &w, bool extra) {
        require(right(w, sums), "bad frontier");
        rows<true>(w, [&](string v) {
            ++raw;
            if (extra) {
                if (right(v, sums)) {
                    rows<true>(v,
                               [](const string &) { throw runtime_error("one more closed row"); });
                }
                return;
            }
            for (size_t i = 0; i < v.size(); i++) {
                if (right(v, all)) {
                    ++open;
                    enqueue(v);
                }
                rotate(v.begin(), v.begin() + 1, v.end());
            }
        });
    }
    void finish() {
        // A solution has a finite initial width. Following it reduces
        // that width by two, so every solution reaches a short center.
        while (!pending.empty()) {
            string w = move(pending.back());
            pending.pop_back();
            require(!shortCenter(w), "realizable center");
            rows<false>(w, [&](const string &v) { enqueue(v); });
        }
        cout << raw << " " << open << " " << visited.size() << " " << work << "\n";
    }
};
} // namespace

int main() try {
    int p, extra, n;
    require(cin >> p >> extra >> n && p >= 2 && p <= maxTime && (extra == 0 || extra == 1) &&
                n > 0 && n <= 500000,
            "expected period, extra row flag and frontier size");
    Check solver;
    for (int i = 0; i < n; i++) {
        string s, w;
        require(cin >> s >> w && int(s.size()) == p && s.size() == w.size() &&
                    s.find_first_not_of("01") == string::npos &&
                    count(s.begin(), s.end(), '1') <= 32,
                "time word");
        for (int j = 0; j < p; j++) {
            int u = w[j] - 'a';
            require(u >= 0 && u < (s[j] == '1' ? 22 : 4), "cut symbol");
            w[j] = char(u + (s[j] == '1' ? 4 : 0));
        }
        solver.exterior(w, extra);
    }
    string junk;
    require(!(cin >> junk) && cin.eof(), "trailing data");
    solver.finish();
} catch (const exception &e) {
    cerr << e.what() << endl;
    return 1;
}
