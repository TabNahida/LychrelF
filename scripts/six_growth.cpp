// One repeated word of width three, including a constant word. Only the
// six-step alternating schedule is needed from base nine on.
#include "return_symmetry.hpp"
#include "six_interiors.hpp"
#include <unordered_map>

namespace {
using namespace std;
using namespace lychrel::six;

struct Queue {
    vector<K> keys;
    vector<Id> table;
    Id head = 0;

    size_t slot(K x) const {
        K h = x * 0x9e3779b97f4a7c15ULL;
        h = (h ^ (h >> 29)) * 0xd1b54a32d192ed03ULL;
        size_t i = (h ^ (h >> 31)) & (table.size() - 1);
        while (table[i] != none && keys[table[i]] != x)
            i = (i + 1) & (table.size() - 1);
        return i;
    }
    void clear(Id limit) {
        head = 0;
        keys.clear();
        if (limit >= 1000000) {
            keys.reserve(limit + 1);
            table.assign(bit_ceil((K(limit) * 5 + 3) / 4), none);
        } else
            table.assign(32, none);
    }
    bool add(K x) {
        if (5 * keys.size() >= 4 * table.size()) {
            table.assign(2 * table.size(), none);
            for (Id i = 0; i < keys.size(); i++)
                table[slot(keys[i])] = i;
        }
        Id &entry = table[slot(x)];
        if (entry != none)
            return false;
        entry = keys.size();
        keys.push_back(x);
        return true;
    }
};

struct Sweep {
    Inward in{"010101"};
    Outward out{"010101"};
    vector<I> digits;
    vector<K> initial;
    set<K> goals;
    unordered_map<K, vector<K>> roots;
    Queue q;
    I inward = 0, outward = 0, run_bases = 0, run_count = 0, triple_bases = 0, triple_count = 0;
    bool audit;

    // Try one direction all the way to a goal or to exhaustion. Expand
    // the root before taking any quotient. For inverse masks, test every
    // rotation and complement of each actual initial edge.
    char walk(const Symmetry &sym, bool forward, Id limit) {
        q.clear(limit);
        const K mask = in.choices;
        if (forward) {
            for (K x : initial)
                q.add(sym.canonical(x));
        } else {
            for (K x : goals)
                q.add(sym.canonical(x));
            roots.clear();
            for (K x : initial)
                sym.each(x, [&](K y) { roots[y & ~mask].push_back(y); });
        }
        while (q.head < q.keys.size()) {
            if (q.keys.size() > limit)
                return '?';
            K x = q.keys[q.head++];
            if (forward) {
                ++inward;
                if (goals.contains(x))
                    return 'H';
                for (const auto &e : in.edges(x, false, audit))
                    q.add(sym.canonical(e.to));
            } else {
                ++outward;
                auto it = roots.find(x & ~mask);
                if (it != roots.end())
                    for (K y : it->second)
                        if (meet(y, x, mask))
                            return 'H';
                for (Key y : out.edges(x, audit))
                    q.add(sym.canonical(y));
            }
        }
        return forward ? 'I' : 'O';
    }

    char test(int b, const string &mode, Id limit) {
        in.radix(b);
        out.radix(b);
        Symmetry group(in);
        middles(digits, in.n, 6, 3, audit);
        auto triples_here = triples(in);
        if (b <= 1000 && triples_here != triples(in, true))
            throw logic_error("triple sets disagree");
        run_count += digits.size();
        run_bases += !digits.empty();
        triple_count += triples_here.size();
        triple_bases += !triples_here.empty();
        goals.clear();
        for (I d : digits)
            goals.insert(in.stable(d));
        for (const auto &item : triples_here)
            goals.insert(item.first);
        if (goals.empty())
            return 'N';
        for (K x : goals)
            group.each(x, [&](K y) {
                if (!goals.contains(y))
                    throw logic_error("noninvariant terminal set");
            });
        initial.clear();
        for (auto e : in.edges(0, true, audit))
            initial.push_back(e.to);
        if (mode == "in" || mode == "out")
            return walk(group, mode == "in", limit);
        if (mode != "both")
            throw invalid_argument("direction");
        // These are independent tests. A side that runs out of space
        // gives no verdict, even if it has already consumed its frontier.
        for (auto [fw, budget] :
             {pair{true, min(limit, Id(1000))}, pair{false, limit}, pair{true, limit / 2}}) {
            char status = walk(group, fw, budget);
            if (status != '?')
                return status;
        }
        return '?';
    }
};
} // namespace

int main() try {
    string method, mode;
    int lo, hi;
    Id limit;
    while (cin >> method >> mode >> lo >> hi >> limit) {
        if ((method != "interval" && method != "packed") ||
            (mode != "in" && mode != "out" && mode != "both") || lo < 9 || lo > hi || hi > 100001 ||
            limit < 2 || limit > 1600000000)
            throw invalid_argument("expected interval|packed both|in|out lo hi cap");
        Sweep s;
        s.audit = method == "packed";
        map<char, int> counts;
        for (int b = lo; b <= hi; b++) {
            char c = s.test(b, mode, limit);
            ++counts[c];
            if (c == 'H' || c == '?')
                cout << c << ' ' << b << '\n';
        }
        cout << "R " << method << ' ' << mode << ' ' << lo << ' ' << hi << ' ' << limit << ' '
             << s.run_bases << ' ' << s.run_count << ' ' << s.triple_bases << ' ' << s.triple_count
             << ' ' << counts['N'] << ' ' << counts['I'] << ' ' << counts['O'] << ' ' << counts['H']
             << ' ' << counts['?'] << ' ' << s.inward << ' ' << s.outward << endl;
    }
    if (!cin.eof())
        throw invalid_argument("input");
} catch (const exception &e) {
    cerr << e.what() << '\n';
    return 1;
}
