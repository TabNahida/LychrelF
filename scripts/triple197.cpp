// Trim the full exterior graph to the nonconstant length-three interiors.
// The root is separate from an internal cut with the same numeric label.
#include "six_interiors.hpp"
#include <tuple>

namespace {
using namespace lychrel::six;
using namespace std;

constexpr int base = 197;
struct Arc {
    Id to;
    int high, low;
};

struct Graph {
    Inward in{"010101"};
    Side seen;
    vector<Key> keys{0};
    vector<vector<Arc>> edges;
    vector<vector<Id>> parents{1};
    map<Id, Triple> stops;

    void expand(Id v) {
        using Label = tuple<Key, int, int>;
        auto successors = [&](bool packed) {
            set<Label> out;
            for (const auto &e : in.edges(keys[v], v == 0, packed))
                out.emplace(e.to, e.high, e.low);
            return out;
        };
        auto next = successors(false);
        if (next != successors(true))
            throw logic_error("column solvers disagree");
        edges.emplace_back();
        for (auto [k, high, low] : next) {
            Id id = seen.add(k, none);
            if (id == none)
                id = seen.match(k, true);
            else {
                keys.push_back(k);
                parents.emplace_back();
            }
            edges.back().push_back({id + 1, high, low});
            parents[id + 1].push_back(v);
        }
    }

    void run() {
        in.radix(base);
        seen.clear(0);
        auto targets = triples(in);
        if (targets != triples(in, true))
            throw logic_error("triple solvers disagree");
        for (Id i = 0; i < keys.size(); ++i)
            expand(i);
        vector<bool> live(keys.size());
        vector<Id> queue;
        for (auto [k, t] : targets) {
            Id id = seen.match(k, true);
            if (id == none)
                continue;
            live[id + 1] = true;
            queue.push_back(id + 1);
            stops.emplace(id + 1, t);
        }
        for (size_t j = 0; j < queue.size(); ++j)
            for (Id i : parents[queue[j]])
                if (!live[i]) {
                    live[i] = true;
                    queue.push_back(i);
                }
        if (!live[0])
            throw logic_error("no exterior path");
        size_t arcs = 0;
        for (const auto &row : edges)
            arcs += row.size();
        cout << "G " << keys.size() << ' ' << arcs << ' ' << queue.size() << ' ' << targets.size()
             << '\n';
        for (auto [id, t] : stops)
            cout << "T " << id << ' ' << t.sum << ' ' << t.axis_digit << ' ' << t.axis << '\n';
        for (Id v = 0; v < keys.size(); ++v)
            if (live[v]) {
                cout << "V " << v;
                for (int i = 0; i < 6; ++i) {
                    int j = in.index[i];
                    if (v == 0)
                        cout << " 0 0";
                    else if (j < 0) {
                        int t = (keys[v] >> in.shift[i]) & 3;
                        cout << ' ' << -(t >> 1) << ' ' << (t & 1);
                    } else {
                        int c = in.bits(keys[v], j) == 2;
                        cout << ' ' << in.read(keys[v], j) - c << ' ' << c;
                    }
                }
                cout << '\n';
                for (auto [to, high, low] : edges[v])
                    if (live[to])
                        cout << "E " << v << ' ' << to << ' ' << high << ' ' << low << '\n';
            }
    }
};
} // namespace

int main() try {
    Graph graph;
    graph.run();
} catch (const std::exception &e) {
    std::cerr << e.what() << '\n';
    return 1;
}
