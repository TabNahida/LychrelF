// Independent end-match upper bound for periods coprime to six.
// Enumerate actual end digits and solve each segment from its output sum.
#define main audit_one_run_driver
#include "audit_one_run_frontiers.cpp"
#undef main
#include <numeric>
#include <string>

namespace {
using namespace std;

// The last matched pair does not have to admit another cyclic row.
void unfiltered(Mask word, const Schedule &s, Key x, vector<Key> &tail) {
    string bits;
    for (int i = 0; i < period; i++)
        bits += char('0' + (word >> i & 1));
    string least = bits;
    int turn = 0, width = 0;
    for (int j = 1; j < period; j++) {
        width += bits[j - 1] == '1' ? 4 : 2;
        string rot = bits.substr(j) + bits.substr(0, j);
        if (rot < least) {
            least = rot;
            turn = width;
        }
    }
    Key flip = 0;
    int pos = 0;
    for (char c : least) {
        if (c == '0')
            flip |= Key(2) << pos;
        pos += c == '1' ? 4 : 2;
    }
    for (int q = 0; q < 13; q++) {
        auto extend = [&](auto &&self, int i, int t, Key y) -> void {
            if (i < 0) {
                if (q == t) {
                    // Rotate back to the least binary word. The ordinary
                    // high carry stores h here and 1-h in the forward code.
                    if (turn)
                        y = (y >> turn) | ((y & ((Key(1) << turn) - 1)) << (pos - turn));
                    tail.push_back(y ^ flip);
                }
                return;
            }
            auto &all = segments[s.length[i]];
            auto &v = all[(x >> s.pos[i]) & (all.size() - 1)];
            for (auto e : v.incoming[t])
                self(self, i - 1, e.before, y | (Key(e.output) << s.pos[i]));
        };
        extend(extend, growth - 1, q, 0);
    }
}
void scan() {
    if (period < 3 || period > 41 || gcd(period, 6) != 1 || growth < 1 || growth > 20 ||
        growth * 2 > period || growth * 3 < period)
        throw invalid_argument("range");
    Roots roots;
    roots.find();
    vector<Cursor> workers(omp_get_max_threads());
    vector<Key> row, tail;
    int height = 0;
    Mask total = 0;
    for (auto &[word, first] : roots.groups) {
        Schedule s(word);
        s.turn = 0;
        row = first;
        for (int depth = 1; !row.empty(); depth++) {
            height = max(height, depth);
            total += row.size();
            if (depth > 3160 || row.size() > 20000000 || total > 10000000000ULL)
                throw runtime_error("unresolved layer");
            if (depth == 3160)
                for (Key v : row)
                    unfiltered(word, s, v, tail);
            for (auto &cursor : workers)
                cursor.next.clear();
            if (row.size() < 8192) {
                for (Key v : row)
                    workers.front().expand(v, s);
            } else {
#pragma omp parallel for schedule(dynamic, 512)
                for (Key v : row)
                    workers[omp_get_thread_num()].expand(v, s);
            }
            row.clear();
            for (auto &cursor : workers)
                row.insert(row.end(), cursor.next.begin(), cursor.next.end());
        }
    }
    cout << "A " << period << " " << growth << " " << roots.groups.size() << " " << height << " "
         << total << " " << tail.size() << '\n';
    sort(tail.begin(), tail.end());
    for (Key x : tail)
        cout << "F " << Mask(x >> 64) << " " << Mask(x) << '\n';
    cout.flush();
}
} // namespace
int main() try {
    prepare(7);
    while (cin >> period >> growth)
        scan();
    if (!cin.eof())
        throw invalid_argument("expected period and growth");
} catch (const std::exception &e) {
    std::cerr << e.what() << '\n';
    return 1;
}
