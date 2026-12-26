// Reject a change in the neutral strips or a finite middle in base seven.
// The input is the *entire* schedule and one orientation of the neutral cut.
// No bound on the size of a separator is assumed. See docs/seven-returns.md.
#include "paired_join.hpp"
namespace {
using namespace lychrel::joins;

void check(bool ok, const char *what) {
    if (!ok)
        throw runtime_error(what);
}

// At a separator, temporal groups extend from one L to just before the
// next L. There may be several H's in the group: only demand and steps
// apply here. In particular we must NOT use Group's terminal test.
struct Seam {
    vector<Group> columns;
    vector<int> index;
    Ring root{};
    int n = 0, loops = 0, height = 0;
    U visited = 0;
    Seam(const string &bits, string c, unsigned low) {
        string pattern;
        int g = 0;
        for (char b : bits)
            pattern += b == '0' ? 'O' : (low >> g++ & 1 ? 'L' : 'H');
        check(low < (1u << g) && popcount(low) >= 2 && 2 * popcount(low) < g, "seam mask");
        auto pivot = pattern.find('L');
        rotate(pattern.begin(), pattern.begin() + pivot, pattern.end());
        rotate(c.begin(), c.begin() + pivot, c.end());
        map<string, int> ids;
        for (size_t i = 0; i < pattern.size();) {
            size_t j = pattern.find('L', i + 1);
            if (j == string::npos)
                j = pattern.size();
            string part = pattern.substr(i, j - i);
            auto [it, fresh] = ids.emplace(part, columns.size());
            if (fresh) {
                vector<Gate> gates;
                for (char q : part)
                    gates.push_back({q == 'L' ? Gate::L : q == 'H' ? Gate::H : Gate::O, 7});
                columns.emplace_back(7, gates);
            }
            index.push_back(it->second);
            Group &a = columns[it->second];
            U x = 0;
            for (size_t k = i; k < j; k++)
                x |= U(a.gate[k - i].neutral(c[k] - '0')) << a.pos[k - i];
            root.at(n++) = a.find(x);
            i = j;
        }
    }
    Group &group(int i) { return columns[index[i]]; }
    int demand(int i, Id u) { return group(i).nodes[u].demand; }
    int next(int i) const { return i + 1 == n ? 0 : i + 1; }

    // Keep exactly the children that have a complete further row. A
    // discarded leaf cannot belong to an infinite departure. No visited
    // set: a cycle would hit a limit and cause failure, not an exclusion.
    void visit(const Ring &v, int depth) {
        check(depth <= 1500 && ++visited <= 1000000000, "seam unresolved");
        height = max(height, depth);
        const vector<Id> *options[cap];
        int first = 0;
        for (int i = 0; i < n; i++) {
            int j = next(i);
            options[i] = &group(i).steps(v[i], demand(j, v[j]));
            check(!options[i]->empty(), "empty seam row");
            if (options[i]->size() < options[first]->size())
                first = i;
        }
        Ring child{};
        auto add = [&](auto &&self, int i, int left) -> void {
            int prev = i ? i - 1 : n - 1;
            for (Id u : *options[i]) {
                if (left != n && group(prev).steps(child[prev], demand(i, u)).empty())
                    continue;
                child[i] = u;
                if (left > 1)
                    self(self, next(i), left - 1);
                else if (!group(i).steps(u, demand(first, child[first])).empty()) {
                    if (!depth && child == root)
                        ++loops;
                    else
                        visit(child, depth + 1);
                }
            }
        };
        add(add, first, n);
    }
};

// Large middle tests with schedule (001)^g and c=(110)^g. Both parities
// become the same ring after rotating by three steps. Its groups all have
// the form L O O H O O, hence exactly 16 bits per label.
using Label = uint16_t;
struct Column {
    Label alive = 0;
    int demand = 0, finish = -1;
    array<vector<Label>, 13> moves;
};
struct Edge {
    Label to, allowed, required;
};
struct Cell {
    Id index;
    Label size;
    bool final;
};
constexpr int width = 7;
using State = array<Label, width>;
struct Uniform {
    vector<Column> table;
    vector<array<Cell, 13>> cells;
    vector<Edge> edges;
    Uniform() : table(65536), cells(65536) {
        Group group(
            7,
            {{Gate::L, 7}, {Gate::O, 7}, {Gate::O, 7}, {Gate::H, 7}, {Gate::O, 7}, {Gate::O, 7}});
        for (unsigned x = 0; x < table.size(); x++) {
            auto node = group.inspect(x);
            auto &u = table[x];
            u.demand = node.demand;
            u.finish = node.final;
            if (u.finish >= 0)
                u.alive = 1u << u.finish;
            for (int t = 0; t < 13; t++) {
                auto emit = [&](U y) {
                    check(y < table.size(), "column label");
                    u.moves[t].push_back(y);
                    u.alive |= 1u << t;
                };
                group.undo(emit, node, 5, t, 0);
            }
        }
        // A local move is dispensable only if its child cannot close
        // and cannot advance for ANY required sum. Iterate to stability.
        bool changed;
        do {
            changed = false;
            for (auto &u : table) {
                Label mask = u.finish >= 0 ? 1u << u.finish : 0;
                for (int t = 0; t < 13; t++) {
                    auto &v = u.moves[t];
                    if (erase_if(v, [&](Label y) { return !table[y].alive; }))
                        changed = true;
                    if (!v.empty())
                        mask |= 1u << t;
                }
                u.alive = mask;
            }
        } while (changed);
        for (unsigned x = 0; x < table.size(); x++) {
            auto &u = table[x];
            for (int t = 0; t < 13; t++) {
                auto &v = u.moves[t];
                check(v.size() <= numeric_limits<Label>::max(), "cell size");
                cells[x][t] = {Id(edges.size()), Label(v.size()), u.finish == t};
                for (Label y : v)
                    edges.push_back({y, table[y].alive, Label(1u << table[y].demand)});
            }
        }
    }
    template <class F> void expand(const State &v, int n, F emit) const {
        Cell options[width];
        int first = 0;
        bool good = true;
        for (int i = 0; i < n; i++) {
            int t = table[v[(i + 1 == n ? 0 : i + 1)]].demand;
            auto col = options[i] = cells[v[i]][t];
            good &= col.final;
            if (!col.size && !good)
                return;
            if (col.size < options[first].size)
                first = i;
        }
        check(!good, "accepting uniform centre");
        if (!options[first].size)
            return;
        State child{};
        auto add = [&](auto &&self, int j, int filter, int left, int start) -> void {
            auto row = options[j];
            for (Id i = row.index; i < row.index + row.size; i++) {
                auto e = edges[i];
                if (!(filter & e.required))
                    continue;
                child[j] = e.to;
                if (left > 1)
                    self(self, j + 1 == n ? 0 : j + 1, e.allowed, left - 1,
                         start ? start : e.required);
                else if (e.allowed & start)
                    emit(child);
            }
        };
        add(add, first, -1, n, 0);
    }
    void run(const string &bits, const string &c) const {
        Center a(7, bits, c, 0), b(7, bits, c, 1);
        int n = a.n;
        check(n >= 2 && n <= width, "ring size");
        State root{};
        for (int i = 0; i < n; i++) {
            auto x = a.cols[i].nodes[0].x;
            check(x == a.cols[0].nodes[0].x && x == b.cols[i].nodes[0].x, "different rotations");
            root[i] = x;
        }
        set<State> first;
        int loops = 0;
        expand(root, n, [&](State v) {
            if (v == root)
                ++loops;
            else {
                // Only at the first departure, use the cyclic symmetry
                // of the entire ring, preserving the order within groups.
                auto u = v;
                for (int i = 1; i < n; i++) {
                    rotate(v.begin(), v.begin() + 1, v.begin() + n);
                    u = min(u, v);
                }
                first.insert(u);
            }
        });
        check(loops == 1, "missing uniform loop");
        vector<pair<State, int>> stack;
        for (auto &v : first)
            stack.emplace_back(v, 1);
        U work = 1;
        int height = 0;
        while (!stack.empty()) {
            auto [u, d] = stack.back();
            stack.pop_back();
            check(++work <= 1000000000 && d <= 2000, "uniform centre unresolved");
            height = max(height, d);
            expand(u, n, [&](const State &v) { stack.emplace_back(v, d + 1); });
        }
        cout << "U " << bits << " " << c << " 0 " << work << " " << height << endl;
    }
};
} // namespace
int main() try {
    using namespace std;
    char kind;
    string s, c;
    int k;
    while (cin >> kind >> s >> c >> k) {
        int g = count(s.begin(), s.end(), '1');
        check(s.size() <= 42 && s.size() == c.size() && g > 0 && g <= 21 &&
                  s.find_first_not_of("01") == string::npos &&
                  c.find_first_not_of("01") == string::npos,
              "schedule");
        if (kind == 'S') {
            Seam test(s, c, k);
            test.visit(test.root, 0);
            check(test.loops == 1, "nonunique seam loop");
            cout << "S " << s << " " << c << " " << k << " " << test.visited << " " << test.height
                 << endl;
        } else if (kind == 'C') {
            lychrel::joins::Center test(7, s, c, k);
            check(test.solve(1000000) == -1, "accepting or unresolved centre");
            cout << "C " << s << " " << c << " " << k << " " << test.states.size() << " "
                 << test.links << endl;
        } else if (kind == 'U') {
            check(k == 0 && int(s.size()) == 3 * g && g % 2 == 0, "ring");
            for (int i = 0; i < g; i++)
                check(s.substr(3 * i, 3) == "001" && c.substr(3 * i, 3) == "110",
                      "unsupported ring");
            static const Uniform test;
            test.run(s, c);
        } else
            throw invalid_argument("mode");
    }
    if (!cin.eof())
        throw invalid_argument("bad input");
} catch (const std::exception &e) {
    std::cerr << e.what() << '\n';
    return 1;
}
