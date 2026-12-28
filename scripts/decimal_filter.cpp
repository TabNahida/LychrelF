// Necessary prefix filter for two successive twelve-step comparisons.
// Read the possible paired rows in time, retaining the first row's id.
// A code q_0 ... q_(k-1) is in base 19, outermost most significant.
#include "decimal_sums.hpp"
#include <ctime>
using namespace std;
namespace {
struct Filter : middle::Solver {
    vector<bool> allowed;
    int distinct = 0;
    Filter() : Solver(true) {}
    void emit(int) override {
        int id = 0;
        for (char x : prefix)
            id = id * 19 + x - 'a';
        if (!allowed[id]) {
            allowed[id] = true;
            ++distinct;
        }
    }
    void scan(const string &row, int k) {
        middle::Word s{};
        int gains = 0;
        middle::require(row.size() == 24, "row size");
        for (size_t j = 0; j < row.size(); j++) {
            middle::require('a' <= row[j] && row[j] <= 'z', "letter");
            s[j] = row[j] - 'a';
            gains += s[j] >= 4;
        }
        middle::require(gains == 6, "growth count");
        solve(s, row.size(), 2 * k + 2);
    }
};
} // namespace
int main(int argc, char **argv) try {
    middle::require(argc == 2, "decimal_filter DEPTH");
    int k = stoi(argv[1]);
    middle::require(1 <= k && k <= 6, "depth");
    int size = 1;
    for (int i = 0; i < k; i++)
        size *= 19;
    map<int, vector<string>> words;
    int id;
    string row;
    while (cin >> id) {
        middle::require(bool(cin >> row) && id >= 0, "entry");
        words[id].push_back(row);
    }
    middle::require(cin.eof() && !words.empty(), "input");
    Filter f;
    uint64_t total = 0;
    for (const auto &[tag, v] : words) {
        f.distinct = 0;
        f.allowed.assign(size, false);
        for (const auto &w : v)
            f.scan(w, k);
        if (f.distinct) {
            cout << tag << " " << f.distinct;
            for (int i = 0; i < size; i++)
                if (f.allowed[i])
                    cout << " " << i;
            cout << "\n";
            total += f.distinct;
        }
    }
    cout.flush();
    middle::require(bool(cout), "output");
    cerr << k << " " << words.size() << " " << f.visits << " " << total << " "
         << double(clock()) / CLOCKS_PER_SEC << endl;
} catch (const exception &e) {
    cerr << e.what() << endl;
    return 1;
}
