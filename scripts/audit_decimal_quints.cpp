// Read the five-pair catalogue in base-19 order.  The verifier needs no
// search state.  It uses whole place-value polynomials, including for
// partially overlapping ends.  Python checks all literal witnesses.
#include "decimal_prefix_audit.hpp"
int main() try {
    std::ios::sync_with_stdio(false);
    std::cin.tie(nullptr);
    prefix_audit::Audit<5>().verify();
} catch (const std::exception &e) {
    std::cerr << e.what() << "\n";
    return 1;
}
