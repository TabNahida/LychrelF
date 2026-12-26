#include "return_cuts.hpp"

namespace {
using namespace lychrel::returns;

struct Range {
    std::string word;
    I lo, hi, stride, skip, limit;
    void check() const {
        if (lo < 3 || hi < lo || hi > 1000000000 || stride <= 0 || stride > hi || skip < 0 ||
            skip > 1000000000 || limit < 1 || limit > 200000000)
            throw std::invalid_argument("invalid range or resource limit");
        Layout layout(word);
        layout.radix(hi);
    }

    void run(bool audit, I digit) const {
        check();
        if (digit && lo != hi)
            throw std::invalid_argument("a fixed middle requires one base");
        I cases = 0, targets = 0, ni = 0, no = 0, left = 0, right = 0;
        std::vector<std::pair<I, std::string>> records;
        std::string failure;
#pragma omp parallel reduction(+ : cases, targets, ni, no, left, right)
        {
            Search search(word);
#pragma omp for schedule(dynamic, 32)
            for (I i = 0; i <= (hi - lo) / stride; ++i) {
                I b = lo + i * stride;
                if (skip && (b - 1) % skip == 0)
                    continue;
                try {
                    middles(search.digits, b - 1, search.forward.p, search.forward.g, audit);
                    if (digit) {
                        if (!std::binary_search(search.digits.begin(), search.digits.end(), digit))
                            throw std::invalid_argument("inadmissible middle");
                        search.digits.assign(1, digit);
                    }
                    if (search.digits.empty())
                        continue;
                    auto a = search.solve(b, limit, audit);
                    ++cases;
                    targets += I(search.digits.size());
                    ni += a.inward;
                    no += a.outward;
                    left += (a.kind == 'I');
                    right += (a.kind == 'O');
                    if (a.kind != 'I' && a.kind != 'O') {
                        std::ostringstream s;
                        s << a.kind << " " << b << " " << a.d << " " << a.seed.size() / 2;
                        for (auto d : a.seed)
                            s << " " << d;
#pragma omp critical
                        records.emplace_back(b, s.str());
                    }
                } catch (const std::exception &error) {
#pragma omp critical
                    failure = std::to_string(b) + ": " + error.what();
                }
            }
        }
        if (!failure.empty())
            throw std::runtime_error(failure);
        std::sort(records.begin(), records.end());
        for (const auto &[base, row] : records)
            std::cout << row << '\n';
        std::cout << "R " << word << " " << lo << " " << hi << " " << stride << " " << skip << " "
                  << limit << " " << cases << " " << targets << " " << ni << " " << no << " " << left
                  << " " << right << " " << records.size() << std::endl;
    }
};

} // namespace

int main(int argc, char **argv) try {
    if ((argc != 2 && argc != 3) ||
        (std::string(argv[1]) != "interval" && std::string(argv[1]) != "packed"))
        throw std::invalid_argument("usage: return_search interval|packed [middle]");
    lychrel::returns::I digit = 0;
    if (argc == 3) {
        digit = std::stoll(argv[2]);
        if (digit <= 0 || std::to_string(digit) != argv[2])
            throw std::invalid_argument("invalid middle");
    }
    std::ios::sync_with_stdio(false);
    std::cin.tie(nullptr);
    Range r;
    while (std::cin >> r.word) {
        if (!(std::cin >> r.lo >> r.hi >> r.stride >> r.skip >> r.limit))
            throw std::invalid_argument("incomplete range");
        r.run(std::string(argv[1]) == "packed", digit);
    }
    return 0;
} catch (const std::exception &e) {
    std::cerr << e.what() << std::endl;
    return 1;
}
