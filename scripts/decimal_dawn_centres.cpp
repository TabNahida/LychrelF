// Exact preimages of a growing palindrome. All widths in each requested
// interval are checked by a cut at the outside and a finite language of
// possible middles. Index 0 always denotes the empty language.
#include "decimal_layers.hpp"
#include <array>
#include <cstdint>
#include <gmpxx.h>
#include <iostream>
#include <string>
#include <unordered_map>
#include <utility>
#include <vector>

namespace {
using namespace std;
using namespace decimal_layers;
using U = uint64_t;

struct Language {
    array<Id, 19> pair{};
    // Bit 0 accepts an empty centre. Bit d+1 accepts the single digit d.
    Id finish = 0;
    bool operator==(const Language &) const = default;
};

struct Hash {
    size_t operator()(const Language &s) const {
        U h = s.finish;
        for (Id i : s.pair)
            h = (h + i) * 0x3799c5068db3ULL;
        return h ^ (h >> 32);
    }
};

// Acyclic word graphs, constructed from the inside out. Each word
// records the sums of opposite pairs and, for odd lengths, a centre.
struct Dictionary {
    vector<Language> words;
    unordered_map<Language, Id, Hash> ids;
    unordered_map<U, Id> unions;

    Dictionary() { insert({}); }
    Id insert(const Language &s) {
        auto [it, fresh] = ids.try_emplace(s, ids.size());
        if (fresh) {
            check(words.size() < 7000000, "centre node limit");
            words.push_back(s);
        }
        return it->second;
    }

    Id merge(Id a, Id b) {
        if (!a || a == b)
            return b;
        if (!b)
            return a;
        if (a > b)
            swap(a, b);
        U key = (U(a) << 32) + b;
        if (auto it = unions.find(key); it != unions.end())
            return it->second;
        Language n = words[a], m = words[b];
        n.finish |= m.finish;
        for (int i = 0; i < 19; i++)
            n.pair[i] = merge(n.pair[i], m.pair[i]);
        return unions[key] = insert(n);
    }

    // On the input to a growing palindrome all sums must be zero
    // or eleven. Thus an unpaired middle digit must be zero.
    Id terminal(int limit) {
        if (limit < 0)
            return 0;
        Language s;
        s.finish = limit ? 3 : 1;
        s.pair[0] = s.pair[11] = terminal(limit - 2);
        return insert(s);
    }
};

struct Preimage : Dictionary {
    const vector<Language> &target;
    unordered_map<U, Id> cache;
    explicit Preimage(const vector<Language> &prev) : target(prev) {}

    // If m = 0 or 1, the output middle has m+log10(d) digits.
    // Interpret leading zeros in the middle at this prescribed width.
    Id close(Id i, Id gate) const {
        int a = offset(gate), c = gate & 1, d = radix(gate);
        Id bits = 0;
        int e = c + a;
        if (0 <= e && e < d)
            bits = (target[i].finish >> (d == 10 ? e + 1 : 0)) & 1;
        for (int x = 0; x < 10; x++) {
            int y = 2 * x + c + 10 * a;
            if (y < 0 || y >= 10 * d)
                continue;
            bool ok = d == 1 ? ((target[i].finish >> (y + 1)) & 1)
                             : (target[target[i].pair[y % 10 + y / 10]].finish & 1);
            if (ok)
                bits |= 2u << x;
        }
        return bits;
    }

    Id invert(Id i, Id gate) {
        if (!i)
            return 0;
        U key = U(i) * 32 + gate;
        if (auto it = cache.find(key); it != cache.end())
            return it->second;
        check(cache.size() < 14000000, "preimage cache limit");
        Language s;
        s.finish = close(i, gate);
        for (auto [q, r, k] : rule.moves[gate]) {
            auto j = target[i].pair[r];
            if (j)
                s.pair[q] = merge(s.pair[q], invert(j, k));
        }
        return cache[key] = insert(s);
    }
};

struct Minimum {
    string least;
    mpz_class count = 0;

    // Keep all shortest inputs, with multiplicities, and the
    // lexicographically least among them. The empty string has length 0.
    void add(const Minimum &other) {
        if (!other.count)
            return;
        if (!count || other.least.size() < least.size()) {
            *this = other;
        } else if (other.least.size() == least.size()) {
            least = min(least, other.least);
            count += other.count;
        }
    }
    void wrap(int q, bool leading) {
        int a = max(int(leading), q - 9);
        int b = min(q, 9);
        check(a <= b, "bad digit pair");
        least = char('0' + a) + least + char('0' + q - a);
        count *= b - a + 1;
    }
};

vector<Minimum> evaluate(const vector<Language> &words) {
    vector<Minimum> best(words.size());
    for (Id i = 1; i < words.size(); i++) {
        auto &s = words[i];
        if (s.finish & 1) {
            best[i] = {"", 1};
        } else if (s.finish) {
            int d = countr_zero(s.finish) - 1;
            best[i] = {to_string(d), popcount(s.finish)};
        } else {
            for (int q = 0; q < 19; q++) {
                Id j = s.pair[q];
                if (!j)
                    continue;
                check(j < i, "non-acyclic language");
                Minimum a = best[j];
                a.wrap(q, false);
                best[i].add(a);
            }
        }
        check(best[i].count != 0, "unproductive node");
    }
    return best;
}

struct Goal {
    int age, depth;
    // First two sums (11,0) give initial digits 11 in the output.
    // After 28 prior additions the first six sums are forced.
    Id allowed(int t, int col) const {
        if (t != age)
            return all_sums;
        if (age >= 27 && col == 1)
            return age == 27 ? 1u : 1u << 11;
        if (age == 28 && col < 6)
            return 1;
        return 1u | (1u << 11);
    }
};

struct Link {
    Id parent;
    int q;
};
struct Split {
    Graph g;
    Goal goal;
    vector<vector<Link>> links;

    Split(int age, int depth) : g(age), goal{age, depth} {
        links.emplace_back();
        for (int q = 1; q <= 18; q++)
            links[0].push_back({0, q});
        for (int t = 0; t < age; t++) {
            auto &row = g.rows[t];
            row.size = 18;
            for (int d : {1, 10})
                for (auto [q, r, k] : rule.moves[encode(d, 0, 0)]) {
                    if (!q || r <= q % 10)
                        continue;
                    if (t + 1 == age && r != 11)
                        continue;
                    row.edges.push_back({q - 1, t + 1 == age ? 0 : r - 1, k});
                }
        }
    }

    bool build() {
        for (int d = 1; d < goal.depth; d++) {
            Lift step(g, goal, d);
            if (!step.apply(12000000))
                return false;
            check(!g.begin && g.length() == goal.age, "cut lost a row");
            auto &list = links.emplace_back();
            list.reserve(g.rows.front().size);
            for (Id i = 0; i < step.allowed[0].size(); i++)
                for (Id s = step.allowed[0][i]; s; s &= s - 1)
                    list.push_back({i, countr_zero(s)});
            check(list.size() == g.rows.front().size, "lost an input");
        }
        return true;
    }

    Minimum scan(int upper) {
        if (!build())
            return {};
        // Maximum.growth gives 2 * gains <= age + 3.
        int m = upper + (goal.age + 3) / 2 - 2 * goal.depth;
        Dictionary last;
        vector<Id> active(g.rows.back().size, last.terminal(m));
        for (int t = goal.age; t-- > 0;) {
            Preimage prior(last.words);
            vector<Id> curr(g.rows[t].size);
            for (auto e : g.rows[t].edges) {
                Id a = prior.invert(active[e.dst], e.gate);
                curr[e.src] = prior.merge(curr[e.src], a);
            }
            if (none_of(curr.begin(), curr.end(), [](Id i) { return i != 0; }))
                return {};
            active.swap(curr);
            last.words.swap(prior.words);
        }

        auto best = evaluate(last.words);
        Minimum result;
        for (Id i = 0; i < active.size(); i++) {
            if (!active[i])
                continue;
            auto v = best[active[i]];
            Id j = i;
            for (int d = goal.depth; d-- > 0;) {
                auto e = links[d][j];
                v.wrap(e.q, d == 0);
                j = e.parent;
            }
            if (int(v.least.size()) <= upper)
                result.add(v);
        }
        return result;
    }
};

mpz_class reverse10(const mpz_class &x) {
    auto s = x.get_str();
    reverse(s.begin(), s.end());
    return mpz_class(s, 10);
}

Minimum narrow(int age) {
    Minimum result;
    for (int i = 1; i < 1000; i++) {
        mpz_class x = i;
        for (int j = 0; j < age; j++)
            x += reverse10(x);
        mpz_class y = x + reverse10(x);
        string s = y.get_str();
        if (s.size() > x.get_str().size() && y == reverse10(y) &&
            s.starts_with(age == 27 ? "11" : "12"))
            result.add({to_string(i), 1});
    }
    return result;
}

void solve(int age, int cut, int limit) {
    Minimum answer = narrow(age);
    answer.add(Split(age, 2).scan(2 * cut - 1));
    answer.add(Split(age, cut).scan(limit));
    check(answer.count > 0, "no witness in the range");
    cout << age + 1 << ' ' << answer.least << ' ' << answer.count << endl;
}
} // namespace

int main(int argc, char **argv) {
    if (argc == 2 && string(argv[1]) == "--small") {
        for (int d : {2, 3})
            for (int age = 1; age < 10; ++age) {
                auto a = Split(age, d).scan(2 * d + 1);
                cout << d << ' ' << age + 1 << ' ' << (a.count ? a.least : "0") << ' ' << a.count
                     << '\n';
            }
        return 0;
    }
    bool second = argc == 2 && string(argv[1]) == "--second-cut";
    check(argc == 1 || second, "usage: decimal_dawn_centres [--second-cut | --small]");
    solve(27, second ? 14 : 13, 56);
    solve(28, second ? 8 : 9, 54);
}
