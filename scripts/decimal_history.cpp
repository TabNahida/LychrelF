// Independent predecessor test for a middle observed partway through a run.
// Build possible columns from the two incoming carries. Backtrack through
// the list of observed sums with a memoized search, finishing at the center.
#include "paired_graph.hpp"
#include <set>
#include <unordered_set>
namespace {
using namespace std;
using paired::require;

int offset(int u) { return u < 4 ? -(u / 2) : (u - 4) / 2 - 1; }
struct Column {
    char q, next;
};
struct Check {
    vector<Column> prev[26][19];
    Check() {
        for (int u = 0; u < 26; ++u)
            for (int q = 0; q <= 18; ++q) {
                int low = q + (u & 1);
                for (int carry : {0, 1}) {
                    int high = q + carry, digit, next;
                    if (u < 4) {
                        if (offset(u) + high / 10)
                            continue;
                        digit = high % 10;
                        next = 2 * carry + low / 10;
                    } else {
                        digit = offset(u) + high / 10;
                        if (digit < 0 || digit > 9)
                            continue;
                        next = 6 + 2 * (q - 10 * (high / 10)) + low / 10;
                        if (carry && q != 9)
                            continue; // Only nine can change the overflow.
                    }
                    prev[u][digit + low % 10].push_back({char(q), char(next)});
                }
            }
    }
    int width, time, which;
    string goal;
    vector<string> words;
    vector<unordered_set<string>> dead;
    set<string> results;

    // At most one original digit remains. Grow its sums outwards,
    // inserting the high digit on every width increase.
    bool center(string_view cut, int start, int count) const {
        string sums(count, char(2 * start));
        for (int u : cut) {
            string add;
            int c = u & 1;
            for (int i = 0; i < count; i++) {
                int v = sums[min(i, count - 1 - i)] + c;
                add += char(v % 10);
                c = v / 10;
            }
            int top = c + offset(u);
            if (top < 0 || top > 9 || (u < 4 && top))
                return false;
            if (u >= 4) {
                add += char(top);
                ++count;
            }
            sums.clear();
            for (int i = 0; i * 2 < count; i++)
                sums += char(add[i] + add[count - 1 - i]);
        }
        return sums.size() <= goal.size() && goal.ends_with(sums);
    }

    // A failed suffix may be reused. A successful suffix must be revisited
    // when enumerating all initial profiles with different outer labels.
    bool recover(const string &cut, int n, string &prefix, bool all) {
        auto &cache = dead[prefix.size()];
        if (cache.contains(cut))
            return false;
        bool found = false;
        if (n <= 1) {
            for (int z = 0; z < (n ? 10 : 1); z++)
                if (center(cut, z, n)) {
                    if (!all)
                        return true;
                    results.insert(n ? prefix + char('a' + 2 * z) : prefix);
                    found = true;
                }
        } else {
            string inner(cut.size(), '\0');
            auto visit = [&](auto &&self, int i, int sum) -> void {
                if (!i) {
                    prefix += char('a' + sum);
                    if (recover(inner, n - 2, prefix, all))
                        found = true;
                    prefix.pop_back();
                    return;
                }
                for (auto [q, key] : prev[int(cut[i - 1])][sum]) {
                    inner[i - 1] = key;
                    self(self, i - 1, q);
                    if (found && !all)
                        return;
                }
            };
            visit(visit, int(cut.size()), goal[prefix.size()]);
        }
        if (!found)
            cache.insert(cut);
        return found;
    }

    bool read() {
        string codes;
        if (!(cin >> width))
            return false;
        require(cin >> time >> which >> goal >> codes && width > 0 && width <= 120 && time > 0 &&
                    time <= 60 && !codes.empty() && codes.size() % 11 == 0 && codes.size() <= 88 &&
                    which >= 0 && size_t(which) < codes.size() / 11 &&
                    int(goal.size()) == (width + 1) / 2,
                "input");
        auto decode = [](string &w, int count) {
            for (char &x : w) {
                require(x >= 'a' && x < 'a' + count, "letter");
                x -= 'a';
            }
        };
        decode(codes, 26);
        decode(goal, 19);
        require(!(width % 2 && (goal.back() & 1)), "odd center sum");
        words.clear();
        for (size_t i = 0; i < codes.size(); i += 11) {
            for (int j = 0; j < 11; j++)
                require((codes[j] >= 4) == (codes[i + j] >= 4), "inconsistent growth");
            words.push_back(codes.substr(i, 11));
        }
        return true;
    }
    void test() {
        results.clear();
        string prefix;
        set<string> cuts{words[which].substr(0, time % 11)};
        for (int h = 1; h <= time; h++) {
            if (int(cuts.begin()->size()) < h) {
                set<string> next;
                for (auto &w : words)
                    for (auto &v : cuts)
                        next.insert(w + v);
                cuts.swap(next);
            }
            bool ok = false;
            dead.clear();
            dead.resize(width / 2 + 1);
            set<string> used;
            for (const auto &word : cuts) {
                string cut = word.substr(word.size() - h);
                if (!used.insert(cut).second)
                    continue;
                int n = width - count_if(cut.begin(), cut.end(), [](int u) { return u >= 4; });
                require(n >= 0, "negative width");
                if (recover(cut, n, prefix, h == time)) {
                    ok = true;
                    if (h != time)
                        break;
                }
            }
            if (!ok) {
                cout << h << '\n';
                return;
            }
        }
        require(!results.empty(), "missing origin");
        cout << 0;
        for (const auto &text : results)
            cout << " " << (text.empty() ? "-" : text);
        cout << '\n';
    }
};
} // namespace
int main() try {
    Check c;
    while (c.read())
        c.test();
    require(cin.eof(), "invalid input");
} catch (const std::exception &e) {
    std::cerr << e.what() << '\n';
    return 1;
}
