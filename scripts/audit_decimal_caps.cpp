// Independent check of the prefix filter for moving decimal comparisons.
// Enumerate predecessors from the forward digit table. Work a whole layer
// at a time from the last comparison back, most significant pair first.
#include "exterior_middle.hpp"
#include <fstream>
#include <numeric>
#include <utility>
namespace {
using namespace std;
using middle::require;
using Code = uint64_t;
using Set = vector<Code>;
struct Vertex {
    int depth;
    array<int, 12> cuts;
    vector<pair<int, Code>> next[2];
};
int read(int lo, int hi) {
    int n;
    require(bool(cin >> n) && lo <= n && n <= hi, "input");
    return n;
}
vector<Vertex> read_graph() {
    vector<Vertex> rows(read(1, 100000));
    for (auto &r : rows) {
        r.depth = read(71, 79);
        int i = read(0, 11);
        for (int j = 0; j < 12; j++) {
            bool gain = (i + j) % 4 == 3;
            int a = read(-1, gain ? 9 : 0), b = read(0, 1);
            r.cuts[j] = (gain ? 4 + 2 * (a + 1) : -2 * a) + b;
        }
        for (int f : {0, 1})
            for (int n = read(0, int(rows.size())); n--;) {
                int v = read(0, int(rows.size()) - 1);
                int word = read(0, 18);
                if (f)
                    word = 19 * word + read(0, 18);
                r.next[f].emplace_back(v, word);
            }
    }
    cin >> ws;
    require(cin.eof(), "trailing graph");
    return rows;
}

void dedup(Set &v) {
    sort(v.begin(), v.end());
    v.erase(unique(v.begin(), v.end()), v.end());
}

struct Inverse {
    vector<pair<int, int>> prev[26][19];
    Code pow[12]{1};
    Inverse() {
        middle::Automaton steps;
        for (int i = 1; i <= 11; i++)
            pow[i] = 19 * pow[i - 1];
        for (int u = 0; u < 26; u++)
            for (int q = 0; q < 19; q++)
                for (auto arc : steps.arc[u][q])
                    prev[u][arc.sum].emplace_back(q, arc.key);
    }
    void collect(int cut, Code y, Code place, Code prefix, Set &out) const {
        int digit = y / place;
        for (auto [q, next] : prev[cut][digit]) {
            Code code = prefix * 19 + q;
            if (place == 1)
                out.push_back(code);
            else
                collect(next, y % place, place / 19, code, out);
        }
    }

    void check(int depth, int parity, int rounds, const string &file) const {
        auto rows = read_graph();
        vector<vector<bool>> reachable(rounds, vector<bool>(rows.size()));
        for (size_t i = 0; i < rows.size(); i++)
            reachable[0][i] = rows[i].depth <= 73;
        for (int t = 1; t < rounds; t++)
            for (size_t i = 0; i < rows.size(); i++)
                if (reachable[t - 1][i])
                    for (auto [z, q] : rows[i].next[parity ^ ((t - 1) & 1)])
                        reachable[t][z] = true;

        vector<Set> later(rows.size());
        for (int t = rounds; t-- > 0;) {
            int k = max(0, depth - (3 * t + parity) / 2);
            int f = parity ^ (t & 1), add = min(k, 1 + f);
            vector<Set> here(rows.size());
            for (size_t j = 0; j < rows.size(); j++)
                if (reachable[t][j]) {
                    Set &v = here[j];
                    if (t == rounds - 1) {
                        require(k <= 2, "terminal dimension");
                        v.resize(pow[k]);
                        iota(v.begin(), v.end(), 0);
                    } else {
                        for (auto [z, b] : rows[j].next[f]) {
                            Code hi = (b / pow[f + 1 - add]) * pow[k - add];
                            for (Code a : later[z])
                                v.push_back(hi + a);
                        }
                        dedup(v);
                    }
                    Set scratch;
                    for (int s = 12; k && s-- > 0 && !v.empty();) {
                        scratch.clear();
                        for (Code q : v)
                            collect(rows[j].cuts[s], q, pow[k - 1], 0, scratch);
                        dedup(scratch);
                        v.swap(scratch);
                    }
                }
            later.swap(here);
        }
        ifstream in(file);
        require(bool(in), "missing filter");
        Code total = 0;
        for (size_t j = 0; j < later.size(); j++)
            if (!later[j].empty()) {
                size_t z, n;
                require(bool(in >> z >> n) && z == j && n == later[j].size(), "filter row");
                for (Code a : later[j]) {
                    Code b;
                    require(bool(in >> b) && a == b, "filter entry");
                }
                total += n;
            }
        in >> ws;
        require(in.eof() && total, "extra or empty filter");
        cout << total << endl;
    }
};
} // namespace
int main(int argc, char **argv) try {
    ios::sync_with_stdio(false);
    cin.tie(nullptr);
    require(argc == 5, "audit_decimal_caps DEPTH PARITY ROUNDS FILTER");
    int k = stoi(argv[1]), f = stoi(argv[2]), r = stoi(argv[3]);
    require(1 <= k && k <= 11 && (f == 0 || f == 1) && 1 <= r && r <= 8, "options");
    Inverse{}.check(k, f, r, argv[4]);
} catch (const exception &e) {
    cerr << e.what() << endl;
    return 1;
}
