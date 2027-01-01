// Witness search for seven prescribed pairs. One code per word. The audit
// reconstructs actual integers and adds ordinary decimal digits. A zero
// code only requests another search; it never asserts a lower bound.
#include <cstdint>
#include <iostream>
#include <algorithm>
#include <stdexcept>
#include <string>
#include "decimal_bcd.hpp"

namespace {
using namespace std;
using U = uint32_t;
using decimal_bcd::B;
using decimal_bcd::hit;
constexpr U first = 47045881; // 19^6
constexpr U last = 19 * first;
constexpr U limit = 11 * (1 + 19 + 2 * 19);
constexpr U maxCode = 11 * (1 + 19 + 19 * 19 + 19 * 19 * 19);

struct Pair {
    U lo, hi;
};

Pair split(U id, int k) {
    U hi = 0, lo = 0;
    for (int j = 0; j < k; j++) {
        int a = id % 19;
        id /= 19;
        lo = lo * 16 + max(0, a - 9);
        hi |= U(min(a, 9)) << (4 * j);
    }
    return {lo, hi};
}

// Increasing number of extra pairs, then their base-19 code. For each
// center try empty first, then 0..9. The first successful code is 1-based.
template <bool brief = false> U findWitness(U v, int depth, int target) {
    if (v < first || v >= last)
        throw invalid_argument("word");
    auto [lo, hi] = split(v, 7);
    U code = 1;
    for (int d = 0, n = 1; d <= depth; d++, n *= 19) {
        B even = (B(hi) << (28 + 8 * d)) | lo, odd = (B(hi) << (32 + 8 * d)) | lo;
        int count = brief && d == 2 ? 2 * 19 : n;
        for (int j = 0; j < count; j++) {
            auto [l, h] = split(j, d);
            B a = B(l) << 28, b = B(h) << (28 + 4 * d);
            if (hit(even | a | b, 14 + 2 * d, target))
                return code;
            code++;
            B x = odd | a | (b << 4);
            for (int z = 0; z < 10; z++, code++)
                if (hit(x | (B(z) << (28 + 4 * d)), 15 + 2 * d, target))
                    return code;
        }
    }
    return 0;
}

// The compact stream retains a code for precisely those rows that
// have no hit among the first 638 candidates. Reproduction checks the
// stream length, the digest of the entire expanded block and each hit.
void compact(int start, int stop, bool expand) {
    bool firstCode = true;
    for (int v = start; v < stop; v++) {
        if (expand) {
            U code = findWitness<true>(v, 2, 45);
            if (!code) {
                if (!(cin >> code) || (code && code <= limit) || code > maxCode)
                    throw invalid_argument("missing or invalid exception code");
            }
            cout << code << '\n';
        } else {
            U code;
            if (!(cin >> code) || code > maxCode)
                throw invalid_argument("missing or invalid witness");
            if (code == 0 || code > limit) {
                if (!firstCode)
                    cout << ' ';
                cout << code;
                firstCode = false;
            }
        }
    }
    if (!expand)
        cout << '\n';
    cin >> ws;
    if (!cin.eof() || !cout.flush())
        throw invalid_argument("excess input or output error");
}

} // namespace

int main(int argc, char **argv) try {
    ios::sync_with_stdio(false);
    cin.tie(nullptr);
    if (argc == 4 && (string(argv[1]) == "pack" || string(argv[1]) == "expand")) {
        int start = stoi(argv[2]), stop = stoi(argv[3]);
        if (start < int(first) || stop > int(last) || stop <= start)
            throw invalid_argument("interval");
        compact(start, stop, string(argv[1]) == "expand");
        return 0;
    }
    if (argc != 3 && argc != 5)
        throw invalid_argument(
            "decimal_seven_pairs depth steps [start stop] or (pack|expand) start stop");
    int depth = stoi(argv[1]), target = stoi(argv[2]);
    if (depth < 0 || depth > 6 || target < 1 || target > 46)
        throw invalid_argument("depth or steps");
    if (argc == 5) {
        int start = stoi(argv[3]), stop = stoi(argv[4]);
        if (start < int(first) || stop > int(last) || stop <= start)
            throw invalid_argument("interval");
        for (int v = start; v < stop; ++v)
            cout << findWitness(v, depth, target) << '\n';
    } else {
        U v;
        while (cin >> v)
            cout << findWitness(v, depth, target) << '\n';
        if (!cin.eof())
            throw invalid_argument("input");
    }
    if (!cout.flush())
        throw runtime_error("output");
    return 0;
} catch (const exception &e) {
    cerr << e.what() << '\n';
    return 1;
}
