// Exhaustive decimal inputs by pairs. Positive-time palindromes and growth.
// Keep a least representative for each itinerary, and count all digit splits.
#include <algorithm>
#include <array>
#include <cstdint>
#include <iostream>
#include <stdexcept>
using namespace std;
namespace {
using U = uint64_t;
struct Row {
    U least = 0, count = 0, profiles = 0;
};
constexpr auto flip = [] {
    array<int, 10000> t{};
    for (int i = 0; i < 10000; ++i)
        t[i] = i % 10 * 1000 + i / 10 % 10 * 100 + i / 100 % 10 * 10 + i / 1000;
    return t;
}();
U reverseFixed(U v, int w) {
    U a = 0;
    for (; w >= 4; w -= 4) {
        a = 10000 * a + flip[v % 10000];
        v /= 10000;
    }
    for (; w; w--) {
        a = a * 10 + v % 10;
        v /= 10;
    }
    return a;
}
constexpr int horizon = 9;
struct Census {
    U tens[20] = {1}, total = 0, assignments = 0;
    Row data[horizon + 1][2][1 << horizon]{};
    int n;
    explicit Census(int width) : n(width) {
        for (int i = 1; i <= 19; i++)
            tens[i] = 10 * tens[i - 1];
    }
    void test(U x, U y, U ways) {
        ++assignments;
        total += ways;
        int w = n, last = -1, mask = 0;
        for (int p = 1; p <= horizon; p++) {
            int e = y >= tens[w];
            if (e == last)
                break;
            last = e;
            w += e;
            U r = reverseFixed(y, w);
            mask = 2 * mask + (y == r);
            auto &row = data[p][e][mask];
            if (!row.least || x < row.least)
                row.least = x;
            row.count += ways;
            ++row.profiles;
            if (p < horizon)
                y += r;
        }
    }
    void fill(int i, U x, U y, U ways) {
        int j = n - 1 - i;
        if (i > j)
            return test(x, y, ways);
        if (i == j) {
            for (int d = !i; d <= 9; ++d)
                test(x + d * tens[i], y + 2 * d * tens[i], ways);
            return;
        }
        for (int q = !i; q <= 18; ++q) {
            int a = max(int(!i), q - 9);
            int splits = min(9, q) - a + 1;
            fill(i + 1, x + a * tens[j] + (q - a) * tens[i], y + q * (tens[i] + tens[j]),
                 ways * splits);
        }
    }
    void run() {
        fill(0, 0, 0, 1);
        if (total != 9 * tens[n - 1])
            throw runtime_error("incomplete census");
        for (int p = 1; p <= horizon; p++)
            for (int g = 0; g < 2; g++)
                for (int m = 0; m < (1 << p); m++) {
                    auto r = data[p][g][m];
                    if (r.count)
                        cout << "M " << n << " " << p << " " << g << " " << m << " " << r.least
                             << " " << r.count << " " << r.profiles << "\n";
                }
        cout << "D " << n << " " << assignments << " " << total << endl;
    }
};
} // namespace
int main() {
    for (int n = 1; n <= 13; n++)
        Census(n).run();
}
