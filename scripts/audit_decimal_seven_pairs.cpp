// Read the short middle codes in increasing base-19 order and recompute
// every positive-time witness with ordinary decimal digits. No packed BCD,
// precomputed distances, or assumptions about an unsuccessful search.
#include <algorithm>
#include <array>
#include <cstdint>
#include <iostream>
#include <stdexcept>

namespace {
using namespace std;
const int beginWord = 47045881;
const int endWord = 19 * beginWord;
using Digits = array<unsigned char, 80>;

void require(bool b) {
    if (!b)
        throw runtime_error("invalid interval or witness");
}

// Store units first. Use the smallest possible high digit, instead of
// the largest one used in the search. The prescribed sums do not change.
void put(Digits &x, int length, int pos, int v) {
    int high = max(int(!pos), v - 9);
    require(high <= 9 && high <= v && v - high <= 9 && 2 * pos < length);
    x[length - 1 - pos] = high;
    x[pos] = v - high;
}

int make(Digits &x, int word, int code) {
    require(beginWord <= word && word < endWord && code > 0);
    int digit = (code - 1) % 11 - 1;
    int index = (code - 1) / 11, width = 0;
    for (int p = 1; index >= p; p *= 19) {
        index -= p;
        require(++width <= 6);
    }
    int n = 14 + 2 * width + (digit >= 0);
    for (int i = 6; i >= 0; i--) {
        put(x, n, i, word % 19);
        word /= 19;
    }
    for (int i = 6 + width; i >= 7; i--) {
        put(x, n, i, index % 19);
        index /= 19;
    }
    if (digit >= 0)
        x[n / 2] = digit;
    require(!word && !index && x[n - 1]);
    return n;
}

int verify(Digits &a, int n, int target) {
    Digits b;
    auto *in = a.data(), *out = b.data();
    for (int j = 1; j <= target; j++) {
        int carry = 0;
        for (int i = 0; i < n; i++) {
            int y = in[i] + in[n - 1 - i] + carry;
            out[i] = y % 10;
            carry = y / 10;
        }
        if (carry)
            out[n++] = 1;
        bool same = true;
        for (int i = 0; i < n / 2; i++)
            if (out[i] != out[n - 1 - i]) {
                same = false;
                break;
            }
        if (same)
            return j;
        swap(in, out);
    }
    throw runtime_error("completion fails to give a palindrome");
}
} // namespace

int main(int argc, char **argv) try {
    ios::sync_with_stdio(false);
    cin.tie(nullptr);
    require(argc == 4);
    int low = stoi(argv[1]), high = stoi(argv[2]), target = stoi(argv[3]);
    require(beginWord <= low && low < high && high <= endWord && target > 0 && target <= 46);
    array<int, 47> hits{};
    array<int, 28> sizes{};
    Digits a;
    for (int word = low; word < high; word++) {
        int code;
        require(bool(cin >> code) && code >= 0);
        if (!code) {
            cout << word << "\n";
            hits[0]++;
            continue;
        }
        int n = make(a, word, code);
        sizes[n]++;
        hits[verify(a, n, target)]++;
    }
    cin >> ws;
    require(cin.eof());
    cout << "times";
    for (int t : hits)
        cout << " " << t;
    cout << "\nwidths";
    for (int s : sizes)
        cout << " " << s;
    cout << "\n";
    require(bool(cout.flush()));
    return 0;
} catch (const std::exception &e) {
    std::cerr << e.what() << '\n';
    return 1;
}
