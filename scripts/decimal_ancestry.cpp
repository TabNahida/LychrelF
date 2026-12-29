// For a decimal word x count y of the same width with T(y)=T(x).
// Count the y with at least one same-width parent separately, and count
// every such parent. Output four nonnegative decimal integers per line.
#include "decimal_ancestry.hpp"

namespace {
using namespace decimal_ancestry;
void solve(const std::string &x) {
    if (x.empty() || x.size() > 100000000 || x.front() == '0' ||
        x.find_first_not_of("0123456789") != std::string::npos)
        throw std::invalid_argument(
            "expected a positive decimal word of at most one hundred million digits");
    Product parents;
    Count reached, grand;
    std::size_t n = x.size();
    for (std::size_t i = 0; i < n / 2; i++) {
        int s = x[i] + x[n - 1 - i] - 2 * '0';
        parents.include(splits(s, i == 0));
        reached.advance(s, i == 0, false);
        grand.advance(s, i == 0, true);
        if (i % 8 == 7) {
            reached.reduce();
            grand.reduce();
        }
    }
    int middle = n % 2 ? x[n / 2] - '0' : -1;
    mpz_class a = parents.finish(), b = reached.finish(middle), c = grand.finish(middle);
    if (a < b || b > c || ((b == 0) != (c == 0)))
        throw std::logic_error("inconsistent counts");
    std::cout << a << " " << b << " " << a - b << " " << c << '\n';
}
} // namespace
int main() try {
    std::string x;
    while (std::cin >> x)
        solve(x);
    if (!std::cin.eof() || std::cin.bad())
        throw std::runtime_error("read error");
    std::cout.flush();
    if (!std::cout)
        throw std::runtime_error("write error");
} catch (const std::exception &e) {
    std::cerr << e.what() << "\n";
    return 1;
}
