// Independent growing-palindrome check, using ordinary carries instead
// of signed offsets. Keep the delayed high digit on a growing step.
// Run the backward pass first and number surviving sums in descending order.
#include <algorithm>
#include <array>
#include <bit>
#include <cstdint>
#include <iostream>
#include <stdexcept>
#include <string>
#include <vector>

namespace {
using namespace std;
using Word = uint32_t;
constexpr Word bit(int i) { return Word(1) << i; }
constexpr Word all = bit(19) - 1;
constexpr uint64_t pattern = 18611475794ull;

struct Option {
    Word source, target, carry;
};
struct Sums {
    Word forward[19]{}, reverse[19]{};
    vector<Option> pairs;

    static Word hit(Word mask, const Word *a) {
        Word out = 0;
        for (; mask; mask &= mask-1)
            out |= a[countr_zero(mask)];
        return out;
    }
};
array<Sums, 44> equations() {
    array<Sums, 44> laws{};
    // A pending digit of 10 means a flat step. 'outer' is the carry
    // leaving the high column. 'inner' is the carry into it.
    for (int state = 0; state < 44; ++state) {
        int pending = state/4, outer = state/2%2, low = state%2;
        Sums &law = laws[state];
        for (int inner : {0, 1})
            for (int a = 0; a < 19; ++a)
                if ((a+inner)/10 == outer) {
                    int high = (a+inner)%10;
                    int b = (a+low)%10 + (pending == 10 ? high : pending);
                    int next = 4*(pending == 10 ? 10 : high)+2*inner+(a+low)/10;
                    law.pairs.push_back({bit(a), bit(b), Word(next)});
                    law.forward[a] |= bit(b);
                    law.reverse[b] |= bit(a);
                }
    }
    return laws;
}
const auto laws = equations();

struct Row {
    Word n = 1;
    vector<Option> arcs;
    vector<Word> possible, start;

    Word number(Word v, Word k) const {
        return start[v] + popcount(possible[v] & ~(k+(k-1)));
    }
    void filter() {
        for (Word i = 0; i < n; ++i) {
            possible[i] &= start[i];
            start[i] = 0;
        }
    }
};

struct Audit {
    bool record, early;
    int gap;
    vector<Row> graph;
    bool overlap = true;
    size_t largest = 0;

    Audit(const string &mode, int s) : record(mode == "record"), early(mode == "any"),
                                     gap(s), graph(s + (record ? 36 : 1)) {
        if (!record && !early && mode != "late")
            throw invalid_argument("bad mode");
        auto read = [](int i) { return (pattern >> (34-i)) & 1; };
        for (int i = 0; i < length(); ++i) {
            for (int g : {1,0}) {
                if (!early && i < 35 && int(read(i)) != g)
                    continue;
                if (record && i >= gap && int(read(i-gap)) != g)
                    continue;
                graph[i].arcs.push_back({0, 0, g ? 6u : 40u});
            }
            overlap &= !graph[i].arcs.empty();
        }
    }
    int length() const { return int(graph.size())-1; }

    // Do not use the ten-bit rule at the initial unrestricted hit.
    Word choices(int i, int j) const {
        if (i == 0 || (i == gap && !record)) {
            if (!j)
                return bit(11);
            if (j < 6 && ((!i && !early) || (i && gap+1 >= 29)))
                return bit(j < 2 ? 11 : 0);
            return bit(0) + bit(11);
        }
        return j ? all : all - bit(0);
    }

    bool extend(int j, size_t limit) {
        for (int i = 0; i <= length(); ++i) {
            auto &r = graph[i];
            r.possible.assign(r.n, choices(i, j));
            r.start.assign(r.n, 0);
        }
        for (int i = length()-1; i >= 0; --i) {
            auto &r = graph[i], &s = graph[i+1];
            for (auto [a,b,k] : r.arcs)
                r.start[a] |= Sums::hit(s.possible[b], laws[k].reverse);
            r.filter();
        }
        for (int i = 0; i < length(); ++i) {
            auto &r = graph[i], &s = graph[i+1];
            for (auto [a,b,k] : r.arcs)
                s.start[b] |= Sums::hit(r.possible[a], laws[k].forward);
            s.filter();
        }
        vector<Row> out;
        size_t total = 0;
        for (auto &r : graph) {
            size_t n = 0;
            for (Word a = 0; a < r.n; ++a) {
                r.start[a] = Word(n);
                n += popcount(r.possible[a]);
            }
            if (!n)
                return false;
            if (total+n > limit) {
                if (!record || int(out.size()) <= gap)
                    throw length_error("audit budget exceeded");
                break;
            }
            total += n;
            out.emplace_back().n = Word(n);
        }
        largest = max(largest, total);
        for (int i = int(out.size())-2; i >= 0; --i) {
            auto &r = graph[i], &s = graph[i+1];
            auto &dest = out[i].arcs;
            dest.reserve(out[i].n);
            for (auto [a,b,k] : r.arcs) {
                if (!r.possible[a] || !s.possible[b])
                    continue;
                for (auto [l,h,n] : laws[k].pairs)
                    if ((l & r.possible[a]) && (h & s.possible[b]))
                        dest.push_back({r.number(a,l), s.number(b,h), n});
            }
            r.arcs = {};
        }
        graph.swap(out);
        return true;
    }

    int test(size_t budget) {
        if (!overlap)
            return 0;
        for (int j = 0; j < 64; ++j)
            if (!extend(j, budget))
                return j+1;
        throw logic_error("gap not excluded");
    }
};
} // namespace

int main() {
    try {
        int s;
        string kind;
        size_t budget;
        while (cin >> kind >> s >> budget) {
            if (s <= 0 || s > 512 || !budget || budget > 100000000)
                throw invalid_argument("invalid limits");
            Audit a(kind,s);
            int d = a.test(budget);
            cout << kind << ' ' << s << ' ' << d << ' ' << a.length()
                 << ' ' << a.largest << endl;
        }
        if (!cin.eof())
            return 1;
    } catch (const exception &e) {
        cerr << e.what() << '\n';
        return 1;
    }
}
