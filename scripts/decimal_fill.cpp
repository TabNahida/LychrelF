// Fill all widths between the shortest example and the spacing construction.
// Try changing only the innermost three pairs and the center digit.
#include <algorithm>
#include <iostream>
#include <stdexcept>
#include <string>

using std::string;
constexpr int depth = 27;
const string base = "102592279571793202267237997620779799280072386219139718687318530";

bool hit(string x) {
    for (int j = 0; j < 40; ++j) {
        string y(x.size(), '0');
        int carry = 0;
        for (int i = int(x.size()) - 1; i >= 0; --i) {
            int v = x[i] + x[x.size() - 1 - i] - 2 * '0' + carry;
            carry = v / 10;
            y[i] += v % 10;
        }
        if (carry)
            y.insert(y.begin(), '1');
        x.swap(y);
        if (j == 26 && !std::equal(x.begin(), x.begin() + x.size() / 2, x.rbegin()))
            return false;
    }
    return std::equal(base.begin(), base.begin() + depth, x.begin()) &&
           std::equal(base.rbegin(), base.rbegin() + depth, x.rbegin());
}

void find_width(int n) {
    string x =
        base.substr(0, depth) + string(n - 2 * depth, '0') + base.substr(base.size() - depth);
    int limit = n % 2 ? 10 : 1;
    for (int k = 0; k <= 3; ++k, limit *= 19) {
        for (int u = 0; u < limit; ++u) {
            int key = u;
            if (n % 2) {
                x[n / 2] = '0' + key % 10;
                key /= 10;
            }
            for (int j = n / 2 - 1; j >= depth; --j) {
                int q = j < int(base.size()) ? base[j] + base[base.size() - 1 - j] - 2 * '0' : 0;
                if (j >= n / 2 - k) {
                    q = key % 19;
                    key /= 19;
                }
                int high = std::max(0, q - 9);
                x[j] = '0' + high;
                x[n - 1 - j] = '0' + q - high;
            }
            if (hit(x)) {
                std::cout << n << ' ' << k << ' ' << u << ' ' << x << '\n';
                return;
            }
        }
    }
    throw std::runtime_error("no fill in this search");
}

int main() try {
    for (int n = 65; n < 132; ++n)
        find_width(n);
    return 0;
} catch (const std::exception &e) {
    std::cerr << e.what() << '\n';
    return 1;
}
