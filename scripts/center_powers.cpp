// Repeated one-overflow exteriors, with a longer center period.
// Group labels are kept in full. Quotient by cyclic time rotations only;
// store each discarded rotation on the parent edge to lift witnesses.
#include "paired_join.hpp"
#include "paired_meet.hpp"
#include <algorithm>
#include <iostream>
#include <stdexcept>
#include <string>
#include <vector>

namespace {
using namespace std;
using namespace lychrel::joins;
using lychrel::outer::Match;
using lychrel::returns::Inward;
using lychrel::returns::Key;
constexpr Id missing = ~Id(0);

string copies(const string &s, int count) {
    string result;
    for (int i = 0; i < count; ++i)
        result += s;
    return result;
}

struct Hash {
    static U mix(U v) {
        v = (v ^ (v >> 30)) * 0xbf58476d1ce4e5b9ULL;
        v = (v ^ (v >> 27)) * 0x94d049bb133111ebULL;
        return v ^ (v >> 31);
    }
    size_t operator()(Key k) const { return mix(U(k) + U(k >> 64) * 0x9e3779b97f4a7c15ULL); }
};

// For a single overflow there is just one high offset to check.
// Only exact neutral cuts count, never an outer product containing one.
void exteriors(int b, const string &bits, Id limit) {
    Inward step(bits);
    step.radix(b);
    vector<Key> queue{0};
    unordered_map<Key, Id, Hash> distance;
    bool stopped = false;
    for (Id i = 0; i < queue.size(); ++i) {
        Key k = queue[i];
        Id depth = i ? distance.at(k) : 0;
        if (i) {
            string c;
            for (int j = 0; j < step.p; ++j) {
                if (step.index[j] < 0) {
                    int z = int((k >> step.shift[j]) & 3);
                    if (z != 1 && z != 2)
                        break;
                    c += char('0' + (z & 1));
                } else {
                    int mask = step.bits(k, 0);
                    if (mask != 1 && mask != 2)
                        break;
                    if (step.read(k, 0) != (b + 1) * (mask - 1) - 1)
                        break;
                    c += char('0' + mask - 1);
                }
            }
            if (c.size() == bits.size())
                cout << "E " << b << " " << bits << " " << c << " " << depth << "\n";
        }
        for (auto e : step.edges(k, !i, false)) {
            if (distance.try_emplace(e.to, depth + 1).second)
                queue.push_back(e.to);
        }
        if (queue.size() > limit) {
            stopped = true;
            break;
        }
    }
    cout << (stopped ? '?' : 'F') << " " << b << " " << bits << " " << queue.size() << "\n";
}

template <int N> struct CyclicCenter {
    using State = array<U, N>;
    static constexpr Id mask = (Id(1) << 29) - 1;
    vector<State> queue;
    vector<Id> parent;
    vector<Id> table;
    size_t slot(const State &x) const {
        U h = x.front();
        for (int j = 1; j < N; ++j)
            h = (h * 0x9e3779b97f4a7c15ULL) ^ x[j];
        size_t i = Hash::mix(h) & (table.size() - 1);
        while (table[i] != missing && queue[table[i]] != x)
            i = (i + 1) & (table.size() - 1);
        return i;
    }
    void add(State x, Id pred) {
        int off = 0;
        if constexpr (N == 2) {
            if (x[0] > x[1]) {
                swap(x[0], x[1]);
                off = 1;
            }
        } else {
            State first = x;
            for (int i = 1; i < N; ++i) {
                rotate(x.begin(), x.begin() + 1, x.end());
                if (x < first) {
                    first = x;
                    off = i;
                }
            }
            x = first;
        }
        if (queue.size() * 3 >= 2 * table.size()) {
            table.assign(max<size_t>(16, table.size() * 2), missing);
            for (Id i = 0; i < queue.size(); ++i)
                table[slot(queue[i])] = i;
        }
        auto &id = table[slot(x)];
        if (id == missing) {
            id = Id(queue.size());
            queue.push_back(x);
            parent.push_back(pred | (Id(off) << 29));
        }
    }
    int run(const Center &center, Id limit) {
        if (limit >= mask || center.n != N)
            throw invalid_argument("state limit");
        const auto &g = center.cols.front();
        State root;
        for (int j = 0; j < N; ++j) {
            const auto &a = center.cols[j];
            if (a.n != g.n || a.nodes[0].x != g.nodes[0].x)
                throw logic_error("different groups");
            for (int i = 0; i < g.n; ++i)
                if (a.gate[i].mode != g.gate[i].mode)
                    throw logic_error("different modes");
            root[j] = a.nodes[0].x;
        }
        add(root, missing);
        array<vector<U>, N> choices;
        array<Node, N> nodes;
        for (Id id = 0; id < queue.size(); ++id) {
            if (queue.size() > limit)
                return -2;
            for (int j = 0; j < N; ++j)
                nodes[j] = g.inspect(queue[id][j]);
            bool closed = true;
            for (int j = 0; j < N; ++j)
                closed &= nodes[j].final == nodes[(j + 1) % N].demand;
            if (closed)
                return int(id);
            bool ok = true;
            for (int j = 0; j < N; ++j) {
                auto &out = choices[j];
                out.clear();
                auto save = [&](U x) { out.push_back(x); };
                g.undo(save, nodes[j], g.n - 1, nodes[(j + 1) % N].demand, 0);
                if (out.empty()) {
                    ok = false;
                    break;
                }
            }
            if (!ok)
                continue;
            State child;
            auto emit = [&](auto &&self, int j) -> void {
                if (queue.size() > limit)
                    return;
                if (j == N) {
                    add(child, id);
                    return;
                }
                for (U v : choices[j]) {
                    child[j] = v;
                    self(self, j + 1);
                }
            };
            emit(emit, 0);
        }
        return -1;
    }
    vector<Id> trace(int goal) const {
        vector<Id> ids;
        for (Id i = Id(goal); i != mask; i = parent[i] & mask)
            ids.push_back(i);
        reverse(ids.begin(), ids.end());
        return ids;
    }
    void emit(const Center &c, const vector<Id> &ids) const {
        vector<Cut> cuts(c.p);
        int shift = 0;
        for (Id i : ids) {
            if (i)
                shift = (shift + int(parent[i] >> 29)) % N;
            for (int j = 0; j < N; ++j) {
                U v = queue[i][(N + j - shift) % N];
                const auto &g = c.cols[j];
                for (int t = 0; t < g.n; ++t)
                    cuts[(c.shift + c.start[j] + t) % c.p] = g.at(v, t);
            }
            for (Cut z : cuts)
                cout << " " << z.a << " " << z.d;
        }
    }
};

template <int N> void test(int b, const string &word, const string &carry, Id limit, bool witness) {
    string bits = copies(word, 2 * N), c = copies(carry, 2 * N);
    Center center(b, bits, c, 0);
    CyclicCenter<N> search;
    int id = search.run(center, limit);
    if (!witness) {
        cout << "C " << b << " " << word << " " << carry << " " << N << " ";
        if (id < 0)
            cout << id;
        else
            cout << search.trace(id).size() - 1;
        cout << " " << search.queue.size() << "\n";
        return;
    }
    if (id < 0)
        throw runtime_error("no center returned");
    Match outside(word);
    if (outside.run(b, {carry}, limit, false) != 'H')
        throw runtime_error("no exterior returned");
    auto path = search.trace(id);
    cout << b << " " << bits << " " << c << " " << outside.digits.size() << " 0 " << path.size() - 1
         << "\nO";
    for (auto [high, low] : outside.digits)
        cout << " " << high << " " << low;
    cout << "\nP";
    search.emit(center, path);
    cout << "\n";
}
} // namespace

int main() try {
    char mode;
    while (cin >> mode) {
        int b;
        string bits;
        Id limit;
        if (!(cin >> b >> bits >> limit) || !limit || limit > 200000000 || b < 3 || b > 100000000 ||
            bits.size() < 2 || bits.size() > 12 || bits != string(bits.size() - 1, '0') + "1")
            throw invalid_argument("invalid base, schedule or budget");
        if (mode == 'E') {
            exteriors(b, bits, limit);
        } else {
            string carry;
            int n;
            if ((mode != 'C' && mode != 'W') || !(cin >> carry >> n) ||
                carry.size() != bits.size() || carry.find_first_not_of("01") != string::npos ||
                n < 1 || n > 4 || 2 * n * bits.size() > 48)
                throw invalid_argument("invalid mode or group count");
            switch (n) {
            case 1:
                test<1>(b, bits, carry, limit, mode == 'W');
                break;
            case 2:
                test<2>(b, bits, carry, limit, mode == 'W');
                break;
            case 3:
                test<3>(b, bits, carry, limit, mode == 'W');
                break;
            case 4:
                test<4>(b, bits, carry, limit, mode == 'W');
                break;
            }
        }
        cout << flush;
    }
    if (!cin.eof())
        throw invalid_argument("truncated input");
    return 0;
} catch (const exception &e) {
    cerr << e.what() << "\n";
    return 1;
}
