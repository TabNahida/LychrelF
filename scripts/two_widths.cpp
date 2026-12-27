// Independent integer-set check of the two-width formulas. No cuts,
// carry states or polynomial data enter this enumeration.
#include <cstdint>
#include <iostream>
#include <vector>

namespace {
using N = std::uint32_t;
constexpr N bound = 5000000;
constexpr unsigned char same = 1, shorter = 2, palindromeParent = 4;

N reverse(N x, N b) {
    N y = 0;
    while (x) {
        y = y * b + x % b;
        x /= b;
    }
    return y;
}

void checkBase(N b) {
    N first = 1;
    for (N d = 1; first <= bound / b; d++, first *= b) {
        N end = first * b;
        std::vector<unsigned char> seen(end - first);
        for (N x = (d == 1 ? first : first / b); x < end; x++) {
            N r = reverse(x, b), y = x + r;
            if (y < first || y >= end)
                continue;
            seen[y - first] |= (x < first ? shorter : same) | (x == r ? palindromeParent : 0);
        }
        N large = 0, small = 0, both = 0, images = 0, palindromes = 0, parents = 0;
        for (N y = first; y < end; y++) {
            auto v = seen[y - first];
            if (!v)
                continue;
            images++;
            large += bool(v & same);
            small += bool(v & shorter);
            if ((v & (same | shorter)) == (same | shorter)) {
                both++;
                palindromes += reverse(y, b) == y;
                parents += bool(v & palindromeParent);
            }
        }
        std::cout << b << " " << d << " " << large << " " << small << " " << both << " " << images
                  << " " << end - first - images << " " << palindromes << " " << parents << "\n";
    }
}
} // namespace

int main() {
    for (N b = 2; b <= 20; b++)
        checkBase(b);
}
