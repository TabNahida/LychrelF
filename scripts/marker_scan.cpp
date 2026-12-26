// Exhaustive control for the avoidance markers. Read the actual digits,
// then check every certified orbit directly, including its starting point.
#include <array>
#include <bit>
#include <cstdint>
#include <iostream>
#include <stdexcept>
#include <string>

namespace {
using Int = std::uint64_t;
using Digits = std::array<int, 64>;

bool witness(int b, int d, int t, const Digits& a) {
    auto q = [&](int j) { return a[j] + a[d-1-j]; };
    if (b == 2) {
        for (int i = 0; i + 3*t + 4 <= d/2; ++i) {
            if (q(i) != 1) continue;
            bool ok = true;
            for (int j = 0; j <= t; ++j) {
                const int k = i+1+3*j;
                if (q(k) != 0 || q(k+1) != 1 || q(k+2) != 2) {
                    ok = false;
                    break;
                }
            }
            if (ok) return true;
        }
        return false;
    }
    int r = std::bit_width(static_cast<unsigned>(b-1));
    int len = 1;
    while (b < 5 ? len < t+2 : 2*r*len+8 <= 6*r+(r+2)*t) ++len;
    for (int i = 0; i+len+3 <= d/2; ++i) {
        if (q(i) < b || q(i+1) >= b-1 || q(i+len+2) >= b-1) continue;
        int j = 0;
        while (j < len && q(i+2+j) == b-1) ++j;
        if (j == len && ((b-1) | q(i) | q(i+1) | q(i+len+2)) % 2) return true;
    }
    return false;
}

void verify(int b, Int n, int t) {
    for (int i = 0; i <= t; ++i) {
        Int rev = 0;
        for (Int x = n; x; x /= b) rev = rev*b + x%b;
        if (rev == n) throw std::logic_error("marker allowed a palindrome");
        if (i < t) n += rev;
    }
}

void scan(int b, int d, int t) {
    if (b < 2 || b > 64 || d < 1 || d > 63 || t < 0 || t > 63)
        throw std::invalid_argument("invalid parameters");
    Int end = 1;
    for (int i = 0; i < d; ++i) {
        end *= b;
        if (end > 100000000) throw std::invalid_argument("too many inputs");
    }
    if ((d+t)*int(std::bit_width(static_cast<unsigned>(b-1))) > 63)
        throw std::invalid_argument("use a smaller control");
    Int count = 0;
    Digits a{};
    a[d-1] = 1;
    for (Int n = end/b; n < end; ++n) {
        if (witness(b, d, t, a)) {
            ++count;
            verify(b, n, t);
        }
        for (int j = 0; j < d && ++a[j] == b; ++j) a[j] = 0;
    }
    std::cout << "{\"base\":" << b << ",\"digits\":" << d << ",\"steps\":" << t
              << ",\"total\":" << end-end/b << ",\"with_marker\":" << count << "}\n";
}
} // namespace

int main(int argc, char** argv) try {
    if (argc != 4) throw std::invalid_argument("usage: marker_scan BASE WIDTH STEPS");
    scan(std::stoi(argv[1]), std::stoi(argv[2]), std::stoi(argv[3]));
} catch (const std::exception& e) {
    std::cerr << e.what() << '\n';
    return 1;
}
