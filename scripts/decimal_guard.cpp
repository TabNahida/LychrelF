// Force the first decimal mismatch of 196 past an arbitrary middle.
// Write the data needed by an independent CPU or CUDA trajectory replay.
#include "decimal_add.hpp"
#include "decimal_frontier.hpp"
#include <algorithm>
#include <bit>
#include <charconv>
#include <chrono>
#include <iostream>
#include <stdexcept>
#include <string>
#include <string_view>
#include <vector>
namespace {
using namespace std;
using namespace orbit_digits;

using namespace guard_frontier;
void emit(unsigned v, int bytes) {
    for (int i = 0; i < bytes; i++)
        cout.put(char((v >> (8 * i)) & 255));
}
void study(int depth, int steps, int limit, const string &seed) {
    auto start = chrono::steady_clock::now();
    Frontier s(depth, limit);
    auto add = routine();
    int n = seed.size();
    vector<Byte> a(steps + n + 1), b(steps + n + 1);
    for (int i = 0; i < n; ++i)
        a[i] = seed[n - 1 - i] - '0';
    for (int i = 0; i < steps; i++) {
        auto q = [&](int j) { return j < n ? int(a[j]) + a[n - 1 - j] : 0; };
        write_cut(s, q, emit);
        int e = add(a.data(), b.data(), n);
        int pos = 0;
        while (pos < (n + e) / 2 && b[pos] == b[n + e - 1 - pos])
            pos++;
        if (pos == (n + e) / 2 || !s.update(q, e, pos + 1))
            throw runtime_error("no certificate at step " + to_string(i + 1));
        n += e;
        a.swap(b);
        reference(s, q);
        if ((i + 1) % 100000 == 0)
            cerr << i + 1 << " " << n << " " << s.m << " " << s.work << " "
                 << chrono::duration<double>(chrono::steady_clock::now() - start).count() << endl;
    }
    cout.flush();
    if (!cout)
        throw runtime_error("write failed");
    cerr << "checked " << steps << " " << n << " " << s.m << " " << s.work << " " << s.layers
         << endl;
}
// Continue using only known outer sums, without a chosen interior.
// Subtracting the two high-side carries discards the ambiguous suffix.
void continueFixed(int m, int horizon) {
    string word;
    if (!(cin >> word) || word.size() < 2u * unsigned(m) || word[0] == '0' ||
        word.find_first_not_of("0123456789") != string::npos)
        throw invalid_argument("invalid endpoint");
    vector<int> q(m), low(m), high(m + 1);
    for (int i = 0; i < m; i++)
        q[i] = word[i] + word[word.size() - i - 1] - 2 * '0';
    int maxMatch = 0, done = 0;
    // Even an indefinitely forced outer cycle is only checked to a finite bound.
    while (m && done < horizon) {
        int c = 0;
        for (int j = 0; j < m; j++) {
            int a = q[j] + c;
            low[j] = a % 10;
            c = a / 10;
        }
        int h = 0, g = 1, p = m;
        for (int j = m - 1; j >= 0; j--) {
            int a = q[j] + h, b = q[j] + g;
            if (a != b)
                p = j;
            high[j + 1] = a % 10;
            h = a / 10;
            g = b / 10;
        }
        if (h != g)
            break;
        high[0] = h;
        int fixed = p + h, first = 0;
        while (first < fixed && low[first] == high[first + 1 - h])
            ++first;
        if (first == fixed)
            break;
        maxMatch = max(first, maxMatch);
        for (int j = 0; j < fixed; j++)
            q[j] = low[j] + high[j + 1 - h];
        m = fixed;
        done++;
    }
    cout << done << " " << m << " " << maxMatch << "\n";
}
} // namespace
int main(int argc, char **argv) try {
    if ((argc == 3 || argc == 4) && string_view(argv[1]) == "--extend") {
        continueFixed(positive(argv[2], 1000000), argc == 4 ? positive(argv[3], 1000000) : 100000);
        return 0;
    }
    if (argc == 5 && string_view(argv[1]) == "--seed") {
        string seed;
        int depth = positive(argv[2], 1000000);
        if (!(cin >> seed) || seed[0] == '0' || seed.size() > 1000000 ||
            seed.size() < 2u * unsigned(depth) ||
            seed.find_first_not_of("0123456789") != string::npos)
            throw invalid_argument("bad seed or overlapping ends");
        study(depth, positive(argv[3], 100000000), positive(argv[4], 65536), seed);
        return 0;
    }
    if (argc != 4)
        throw invalid_argument(
            "usage: decimal_guard (ZEROS | --seed DEPTH) STEPS LIMIT > cuts.bin");
    study(positive(argv[1], 100000000) + 3, positive(argv[2], 100000000), positive(argv[3], 65536),
          "196");
} catch (const std::exception &e) {
    cerr << e.what() << endl;
    return 1;
}
