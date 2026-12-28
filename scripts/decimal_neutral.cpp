// Exact finite centers in the neutral eleven- and twelve-step frames.
#include "decimal_sums.hpp"
#include <ctime>
#include <fstream>
using namespace std;
namespace {
struct Neutral : middle::Solver {
    int phase = 0, length = 0;
    Neutral() : Solver(false) {}
    map<int, vector<string>> limits;
    void read(int p, int m, const char *name) {
        ifstream f(name);
        int j;
        string q;
        while (f >> j) {
            middle::require(bool(f >> q) && j >= 0 && j < p && 2 * q.size() <= size_t(m),
                            "prefix record");
            limits[j].push_back(q);
        }
        middle::require(f.eof() && !limits.empty(), "prefix input");
    }
    void emit(int center) override {
        cout << "F " << phase << " " << length << " " << (prefix.empty() ? "_" : prefix) << " "
             << center << "\n";
    }
    void run(int p, int rounds, int m, int start) {
        const string bits = p == 11 ? "00001110001" : "000100010001";
        const string carry = p == 11 ? "00111010011" : "001010110101";
        middle::Word s{};
        int n = rounds * p, up = 0;
        for (int i = 0; i < n; i++) {
            int j = (start + i) % p;
            bool gain = bits[j] == '1', c = carry[j] == '1';
            up += gain;
            s[i] = gain ? (c ? 25 : 4) : (c ? 1 : 2);
        }
        middle::require(up <= 16, "exact small-center range");
        phase = start;
        length = m;
        visits = count = 0;
        if (limits.empty())
            solve(s, n, m);
        else {
            restrictTo(limits[start]);
            solve(s, n, m, &trie[0]);
        }
        cout << "D " << start << " " << m << " " << count << endl;
        cerr << start << " " << m << " " << visits << " " << count << " "
             << double(clock()) / CLOCKS_PER_SEC << endl;
    }
};
} // namespace
int main(int argc, char **argv) try {
    middle::require(argc == 4 || argc == 5 || (argc == 6 && string(argv[4]) == "--prefixes"),
                    "decimal_neutral PERIOD ROUNDS WIDTH [PHASE | --prefixes FILE]");
    int p = stoi(argv[1]), r = stoi(argv[2]), m = stoi(argv[3]);
    int start = argc == 5 ? stoi(argv[4]) : -1;
    middle::require((p == 11 || p == 12) && r >= 1 && r <= 4 && 2 <= m && m <= 48 && start >= -1 &&
                        start < p,
                    "case");
    Neutral a;
    if (argc == 6)
        a.read(p, m, argv[5]);
    for (int i = 0; i < p; i++)
        if (start < 0 || i == start)
            a.run(p, r, m, i);
    middle::require(bool(cout), "output failed");
} catch (const exception &e) {
    cerr << e.what() << endl;
    return 1;
}
