// Full exterior search without marks. The first row uses CPU necklace generation.
#include "exterior_scan.cuh"
namespace {
using namespace exterior;
using State = Plain;
struct Frontier : Scan<State> {
    vector<State> roots;
    using Scan<State>::Scan;
    void flush() {
        if (roots.empty())
            return;
        U n = roots.size();
        a.copy(roots.data(), n);
        search(n);
        roots.clear();
    }
    vector<int> follow[19];
    int digit[WIDTH + 1];
    Count input = 0;
    map<int, Count> count;
    vector<Count> omit;
    bool allowed[WIDTH + 1][19][19]{};
    // Enumerate the least rotation of each cyclic sum word. In the
    // backward run take the least rotation in reversed time first, then
    // put the cuts into precisely the same time origin as in the first run.
    void visit() {
        State row{};
        Count bits = 0;
        int gain = 0, first = 0;
        if (reverse)
            for (int j = 1; j < p; j++)
                if (digit[j] == digit[0]) {
                    int a = j, b = first;
                    for (int k = 0; k < p; k++) {
                        if (digit[a] != digit[b]) {
                            if (digit[a] < digit[b])
                                first = j;
                            break;
                        }
                        a = a ? a - 1 : p - 1;
                        b = b ? b - 1 : p - 1;
                    }
                }
        for (int i = 0; i < p; ++i) {
            int q = digit[first];
            first = reverse ? (first ? first - 1 : p - 1) : first + 1;
            int next = digit[first];
            int u;
            if (reverse) {
                int high = next - q % 10;
                bool growth = q >= 9 && high == 1;
                int A = q - (growth ? 10 : 1) * high;
                u = (growth ? 4 + 2 * (A + 1) : -2 * A) + q / 10;
            } else {
                bool growth = q >= 10 || (q == 9 && next == 10);
                u = growth ? 4 + 2 * (q - 9) + (q >= 10) : 2 * (next - 2 * q);
            }
            bits = bits * 2 + (u >= 4);
            gain += u >= 4;
            row.sym[reverse ? p - 1 - i : i] = u;
        }
        ++input;
        ++count[gain];
        if (binary_search(omit.begin(), omit.end(), bits)) {
            ++skipped;
            return;
        }
        ++selected;
        roots.push_back(row);
        if (roots.size() == cap / 4)
            flush();
    }
    // A prefix of period r may use the matching digit or a larger one.
    void list(int d, int period) {
        int x = digit[d - 1];
        for (int y : follow[x]) {
            if (d == p) {
                if (y == digit[0] && p % period == 0) {
                    digit[d] = y;
                    visit();
                }
            } else if (y >= digit[d - period] && allowed[p - d][y][digit[0]]) {
                digit[d] = y;
                list(d + 1, y == digit[d - period] ? period : d + 1);
            }
        }
    }
    void run(const vector<string> &skip) {
        roots.reserve(cap / 4);
        if (reverse) {
            for (int v = 1; v <= 18; v++)
                for (int q = 1; q <= 18; q++)
                    for (int h : {0, 1}) {
                        int carry = (q + h) / 10;
                        if (q >= 10 && h)
                            continue;
                        if (q % 10 + (carry ? 1 : q + h) == v)
                            follow[v].push_back(q);
                    }
        } else {
            for (int q = 1; q <= 18; q++) {
                if (q >= 10)
                    follow[q] = {q - 9};
                else if (q == 9)
                    follow[q] = {18, 10};
                else
                    follow[q] = {2 * q, 2 * q + 1};
            }
        }
        for (const string &s : skip) {
            require(!s.empty() && p % s.size() == 0 && s.find_first_not_of("01") == string::npos,
                    "excluded pattern");
            for (U shift = 0; shift < s.size(); ++shift) {
                Count mask = 0;
                for (int i = 0; i < p; ++i)
                    mask = 2 * mask + (s[(shift + i) % s.size()] == '1');
                omit.push_back(mask);
            }
        }
        sort(omit.begin(), omit.end());
        for (int b = 1; b <= 18; b++) {
            allowed[0][b][b] = true;
            for (int j = 1; j <= p; j++)
                for (int x = b; x <= 18; x++) {
                    for (int y : follow[x]) {
                        allowed[j][x][b] |= allowed[j - 1][y][b];
                    }
                }
            digit[0] = b;
            list(1, 1);
        }
        flush();
        for (auto [g, n] : count)
            cout << "R " << g << " " << n << "\n";
        for (int i = 1; i <= height; i++)
            cout << "L " << i << " " << widths[i] << "\n";
        cout << "D " << p << " " << input << " " << skipped << " " << height << " " << walked << " "
             << hits << endl;
        cerr << "time " << elapsed() << " " << walked << " " << maxwidth << endl;
    }
};
} // namespace
int main(int argc, char **argv) try {
    if (argc < 5)
        throw runtime_error("cuda_exterior PERIOD DEPTH REVERSE CAPACITY [EXCLUDED_PATTERN ...]");
    int p = stoi(argv[1]), d = stoi(argv[2]), rev = stoi(argv[3]), cap = stoi(argv[4]);
    require(2 <= p && p <= 64 && 1 <= d && d <= 100000 && (rev == 0 || rev == 1) && cap >= 256 &&
                cap < 100000000,
            "input");
    gpu(cudaSetDeviceFlags(cudaDeviceScheduleBlockingSync));
    gpu(cudaSetDevice(0));
    Frontier(p, d, rev, cap).run(vector<string>(argv + 5, argv + argc));
} catch (const exception &e) {
    cerr << e.what() << endl;
    return 1;
}
