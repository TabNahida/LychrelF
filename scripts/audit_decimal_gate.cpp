// Independent open filter for a fixed, repeated row in each phase.
// Enumerate the inner time words pair by pair rather than reversing blocks.
#include "decimal_sums.hpp"
#include <charconv>
#include <map>
#include <unordered_set>
using namespace std;
namespace {
struct Filter : middle::Solver {
    unordered_set<uint64_t> words;
    Filter() : Solver(true) {}
    void emit(int) override {
        uint64_t code = 0;
        for (char n : prefix)
            code = 19 * code + n - 'a';
        words.insert(code);
    }
};
int parameter(string_view s, int limit) {
    int x = 0;
    auto [p, e] = from_chars(s.data(), s.data() + s.size(), x);
    middle::require(e == errc{} && p == s.data() + s.size() && x > 0 && x <= limit, "range");
    return x;
}
} // namespace
int main(int argc, char **argv) try {
    middle::require(argc == 3, "audit_decimal_gate DEPTH ROUNDS");
    int k = parameter(argv[1], 12), r = parameter(argv[2], middle::maxTime / 12);
    Filter s;
    int phase, v;
    map<int, middle::Word> paths;
    while (cin >> phase) {
        middle::require(bool(cin >> v) && v == phase && !paths.contains(phase),
                        "expected unique singleton group per phase");
        auto &w = paths[phase];
        int growth = 0;
        for (int i = 0; i < 12; i++) {
            int c;
            middle::require(bool(cin >> c) && c >= 0 && c < 26, "letter");
            w[i] = c;
            growth += c >= 4;
        }
        middle::require(growth == 3, "growth");
        for (int i = 12; i < 12 * r; i++)
            w[i] = w[i % 12];
    }
    middle::require(cin.eof() && !paths.empty(), "rows");
    for (const auto &[i, w] : paths) {
        s.words.clear();
        s.count = s.visits = 0;
        s.solve(w, 12 * r, 2 * k + 2);
        if (s.words.empty())
            continue;
        vector<uint64_t> a(s.words.begin(), s.words.end());
        sort(a.begin(), a.end());
        cout << i << " " << a.size();
        for (auto x : a)
            cout << " " << x;
        cout << '\n';
    }
    cout.flush();
    middle::require(bool(cout), "write");
} catch (const exception &e) {
    cerr << e.what() << '\n';
    return 1;
}
