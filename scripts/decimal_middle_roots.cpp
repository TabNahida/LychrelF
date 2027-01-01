// Counts at the two cuts of a prescribed prefix of opposite sums.
// The input alphabet is 0,...,9,A,...,I. A leading I fixes two nines,
// so a predecessor must have exactly the given width.
#include "decimal_ancestry.hpp"

namespace {
using namespace decimal_ancestry;

void solve(const std::string &q) {
    if (q.empty() || q[0] != 'I' || q.find_first_not_of("0123456789ABCDEFGHI") != std::string::npos)
        throw std::invalid_argument("expected a sum word beginning with I");
    Product all;
    Count images, sources;
    for (std::size_t i = 0; i < q.size(); ++i) {
        int s = q[i] <= '9' ? q[i] - '0' : 10 + q[i] - 'A';
        all.include(splits(s, i == 0));
        images.advance(s, i == 0, false);
        sources.advance(s, i == 0, true);
        if (i % 8 == 7) {
            images.reduce();
            sources.reduce();
        }
    }
    auto p = all.finish();
    images.reduce();
    sources.reduce();
    auto a = images.factor.finish();
    auto b = sources.factor.finish();
    auto emit = [](const mpz_class &n) {
        if (n < 0)
            throw std::logic_error("negative count");
        std::cout << n << '\n';
    };
    emit(p);
    for (const auto &v : images.row)
        emit(v);
    for (const auto &v : sources.row)
        emit(v);
    emit(a);
    emit(b);
    emit(p - a * (images.row[0] + images.row[3]));
    emit(p - a * (images.row[0] + images.row[1] + images.row[2] + images.row[3]));
}
} // namespace

int main() try {
    std::string q;
    while (std::cin >> q)
        solve(q);
    if (!std::cin.eof() || std::cin.bad())
        throw std::runtime_error("read error");
    std::cout.flush();
    if (!std::cout)
        throw std::runtime_error("write error");
} catch (const std::exception &e) {
    std::cerr << e.what() << '\n';
    return 1;
}
