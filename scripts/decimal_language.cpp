// Exact palindrome-visit masks on positive decimal inputs of arbitrary width.
// See LanguageTrace.lean for the path relation. Six bits per output record
// the signed gate including its width factor, and any mismatch seen so far.
#include "decimal_layers.hpp"
#include <iostream>
#include <map>
#include <string>
#include <unordered_map>
#include <unordered_set>

namespace {
using namespace std;
using namespace decimal_layers;
using State = __uint128_t;
constexpr int horizon = 19, outside = 26;
constexpr Id limit = 3000000;
struct Hash {
    size_t operator()(State x) const {
        auto z = uint64_t(x) ^ (uint64_t(x >> 64) * 1181783497276652981ull);
        z = (z ^ (z >> 30)) * 13787848793156543929ull;
        return z ^ (z >> 29);
    }
};

struct Choice {
    Id sum, gate, different;
};
struct Steps {
    vector<Choice> at[outside + 1][19];
    Steps() {
        for (int s = 0; s < outside; ++s) {
            for (auto [q, r, gate] : rule.moves[s]) {
                Id low = (q + (s & 1)) % 10;
                Choice step{r, gate, r != 2 * low};
                at[s][q].push_back(step);
                if (offset(s) == 0 && !(s & 1) && q != 0 && r > low)
                    at[outside][q].push_back(step);
            }
        }
    }
};
const Steps choices;
State reverse_digits(State x, int width) {
    State y = 0;
    for (int i = 0; i < width; ++i) {
        y = y * 10 + x % 10;
        x /= 10;
    }
    return y;
}
bool singleton(const string &word) {
    for (int a = 1; a <= 9; ++a) {
        State x = a, power = 10;
        int width = 1;
        bool ok = true;
        for (char bit : word) {
            x += reverse_digits(x, width);
            if (x >= power) {
                power *= 10;
                ++width;
            }
            if ((x == reverse_digits(x, width)) != (bit == '1')) {
                ok = false;
                break;
            }
        }
        if (ok)
            return true;
    }
    return false;
}
// The initial centre is empty or a single digit, including zero.
// A later centre can have up to 20 digits. Keep its leading zeroes.
bool finish(const string &word, State state) {
    for (int digit = -1; digit <= 9; ++digit) {
        State x = max(0, digit), power = digit < 0 ? 1 : 10;
        int width = digit >= 0;
        State t = state;
        bool ok = true;
        for (char bit : word) {
            int gate = t & 31, a = offset(gate);
            State y = x + reverse_digits(x, width) + (gate & 1);
            if (a < 0 && y < power) {
                ok = false;
                break;
            }
            y = a < 0 ? y - power : y + power * a;
            if (radix(gate) == 10) {
                power *= 10;
                ++width;
            }
            if (y >= power || ((!(t & 32) && y == reverse_digits(y, width)) != (bit == '1'))) {
                ok = false;
                break;
            }
            t >>= 6;
            x = y;
        }
        if (ok)
            return true;
    }
    return false;
}

using Set = unordered_set<State, Hash>;
struct Test {
    int shift = 0;
    const Set *allowed = nullptr;
};
struct Search {
    string word;
    int n;
    Test test[horizon + 1]{};
    vector<State> work;
    unordered_map<State, Id, Hash> ids;
    vector<pair<Id, Id>> edges;
    vector<Id> accept;
    bool collect;
    explicit Search(string w, bool all) : word(move(w)), n(word.size()), collect(all) {}
    void column(Id src, State old, int j, Id sum, State next) {
        const auto &t = test[j];
        if (t.allowed && !t.allowed->contains(next >> t.shift))
            return;
        if (j == n) {
            auto [it, fresh] = ids.try_emplace(next, work.size());
            if (fresh) {
                check(work.size() < limit, "state budget exhausted");
                work.push_back(next);
            }
            if (collect && src != missing)
                edges.emplace_back(it->second, src);
            return;
        }
        int s = src == missing ? outside : int(old & 31);
        for (auto [q, gate, mismatch] : choices.at[s][sum]) {
            Id bad = mismatch || (old & 32);
            if (bad && word[j] == '1')
                continue;
            State digit = gate + 32 * bad;
            column(src, old >> 6, j + 1, q, next | (digit << (6 * j)));
        }
    }
    bool run() {
        for (Id q = 1; q <= 18; ++q)
            column(missing, 0, 0, q, 0);
        for (Id i = 0; i < work.size(); ++i) {
            State state = work[i];
            if (finish(word, state)) {
                if (!collect)
                    return true;
                accept.push_back(i);
            }
            for (Id q = 0; q <= 18; ++q)
                column(i, state, 0, q, 0);
        }
        return !accept.empty();
    }
    // Keep precisely the reachable states that can still reach a centre.
    Set live() {
        run();
        vector<vector<Id>> pred(work.size());
        for (auto [dst, src] : edges)
            pred[dst].push_back(src);
        vector<bool> seen(work.size());
        for (auto i : accept)
            seen[i] = true;
        for (size_t j = 0; j < accept.size(); ++j) {
            for (auto i : pred[accept[j]]) {
                if (!seen[i]) {
                    seen[i] = true;
                    accept.push_back(i);
                }
            }
        }
        Set result;
        for (auto i : accept)
            result.insert(work[i]);
        return result;
    }
};

// A real path restricted to consecutive times is still reachable at the
// same depth. It may need MORE pairs to finish, since width never shrinks.
struct Windows {
    map<string, Set> sets;
    void restrict(Search &s) {
        for (int j = 7; j <= s.n; ++j) {
            string tail = s.word.substr(j - 7, 7);
            if (s.n <= 7 || count(tail.begin(), tail.end(), '1') < 3)
                continue;
            // Select the densest affordable local tests. Always recurse
            // on strictly shorter words. Skipping any test is safe.
            int k = min({9, j, s.n - 1});
            if (k > 7 && count(s.word.begin() + j - k, s.word.begin() + j, '1') < 4)
                k = 7;
            tail = s.word.substr(j - k, k);
            auto [it, fresh] = sets.try_emplace(tail);
            if (fresh) {
                Search small(tail, true);
                restrict(small);
                it->second = small.live();
            }
            s.test[j] = {6 * (j - k), &it->second};
        }
    }
};
} // namespace

int main() try {
    Windows cache;
    string mask;
    while (cin >> mask) {
        check(mask.size() <= horizon && mask.find_first_not_of("01") == string::npos,
              "expected 1 to 19 bits");
        Search s(mask, false);
        cache.restrict(s);
        bool possible = singleton(mask) || s.run();
        cout << mask << ' ' << (possible ? "yes" : "no") << ' ' << s.work.size() << '\n';
    }
    check(cin.eof(), "input failure");
} catch (const std::exception &e) {
    std::cerr << e.what() << '\n';
    return 1;
}
