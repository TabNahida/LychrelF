// 0101 with two equal strips. Search for each allowed digit separately.
#include <string>
#ifdef INDIVIDUAL_CUTS
#include "four_orbit.hpp"
#else
#include "return_cuts.hpp"
#endif

int main() try {
    int b, d;
#ifdef INDIVIDUAL_CUTS
    OrbitFour audit;
#else
    lychrel::returns::Search search("0101");
#endif
    while (std::cin >> b) {
        if (!(std::cin >> d) || b < 26 || b > 1000001 || d <= 0 || d >= b - 1 || (15 * d) % (b - 1))
            throw std::invalid_argument("base or digit");
#ifdef INDIVIDUAL_CUTS
        audit.b = b;
        int w = audit.solve(b, {audit.target(d)},
                            b > 500001   ? 2000000000
                            : b > 250001 ? 810000000
                                         : 360000000);
        if (w == -2)
            throw std::runtime_error("individual search incomplete at " + std::to_string(b));
        std::cout << b << " " << d << " " << std::max(w, 0) << " " << audit.work;
#else
        search.digits.assign(1, d);
        auto a = search.solve(b, b > 250001 ? 460000000 : 140000000, false);
        if (a.kind == '?')
            throw std::runtime_error("product search incomplete at " + std::to_string(b));
        std::cout << b << " " << d << " " << a.seed.size() / 2 << " " << a.inward + a.outward;
        for (auto x : a.seed)
            std::cout << " " << x;
#endif
        std::cout << '\n';
    }
    if (!std::cin.eof())
        throw std::invalid_argument("invalid input");
    return 0;
} catch (const std::exception &e) {
    std::cerr << e.what() << '\n';
    return 1;
}
