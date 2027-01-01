// Third tensor powers of the decimal inverse-column maps. Read the same
// opposite sum on the three paths. Work in units of 1/2520^2.
#include <algorithm>
#include <array>
#include <cstdint>
#include <gmpxx.h>
#include <iostream>
#include <map>
#include <stdexcept>
#include <vector>

namespace {
using Triple = std::array<int, 3>;
using Row = std::array<std::vector<int>, 19>;
using Matrix = std::vector<std::vector<std::uint32_t>>;
using Vector = std::vector<mpz_class>;

int compressed(int cut, int digit) {
    if (digit < 0)
        return cut;
    int top = cut / 2;
    int r = (digit + top + 11 - cut % 2) % 11;
    return 2 * r + top;
}

// Start from a sum of two *input* digits. A shifted path has a saved
// output digit on the low side. The next low digit is still free.
Row read(int cut, int saved) {
    Row out;
    for (int r = 0; r <= 18; ++r) {
        int low = (r + cut % 2) % 10;
        if (saved >= 0 && saved != low)
            continue;
        for (int high = 0; high < 2; ++high) {
            int a = r + high - 10 * (cut / 2);
            if (a < 0 || a > 9)
                continue;
            int next = 2 * high + (r + cut % 2) / 10;
            if (saved < 0)
                out[a + low].push_back(next);
            else
                for (int b = 0; b <= 9; ++b)
                    out[a + b].push_back(compressed(next, b));
        }
    }
    for (auto &v : out) {
        std::sort(v.begin(), v.end());
        if (v.size() > 2 || (v.size() == 2 && v.front() == v.back()))
            throw std::logic_error("ambiguous edge");
    }
    return out;
}

std::map<int, Row> transitions(bool slide) {
    std::map<int, Row> rows;
    for (int d = slide ? 0 : -1; d < (slide ? 10 : 0); ++d)
        for (int cut = 0; cut < 4; ++cut) {
            Row y = read(cut, d);
            auto [it, ok] = rows.emplace(compressed(cut, d), y);
            if (!ok && it->second != y)
                throw std::logic_error("the reduction lost a state");
        }
    return rows;
}

// Permuting the three paths does not change any count. Include the
// two mixed triples at residue 10 even though no diagonal reaches them.
Matrix transfer(bool slide) {
    const auto rows = transitions(slide);
    int n = int(rows.size());
    std::map<Triple, int> index;
    for (int i = 0; i < n; ++i)
        for (int j = i; j < n; ++j)
            for (int k = j; k < n; ++k)
                if (!slide || i / 2 == k / 2)
                    index.emplace(Triple{i, j, k}, int(index.size()));
    if (index.size() != (slide ? 44u : 20u))
        throw std::logic_error("wrong dimension");
    Matrix a(index.size(), std::vector<std::uint32_t>(index.size()));
    for (const auto &[s, i] : index)
        for (int q = 0; q <= 18; ++q) {
            int cost = 2520 / std::min(q + 1, 19 - q);
            for (int x : rows.at(s[0])[q])
                for (int y : rows.at(s[1])[q])
                    for (int z : rows.at(s[2])[q]) {
                        Triple t{x, y, z};
                        std::sort(t.begin(), t.end());
                        a[i][index.at(t)] += cost * cost;
                    }
        }
    return a;
}

// The iteration only proposes a vector. The checker recomputes every
// image and compares integer ratios, with no reliance on convergence.
Vector candidate(const Matrix &a) {
    mpz_class scale;
    mpz_ui_pow_ui(scale.get_mpz_t(), 10, 48);
    Vector v(a.size(), scale);
    for (int j = 0; j < 2400; ++j) {
        Vector w(v.size());
        for (std::size_t r = 0; r < a.size(); ++r)
            for (std::size_t t = 0; t < a.size(); ++t)
                if (a[r][t])
                    w[r] += a[r][t] * v[t];
        const mpz_class hi = *std::max_element(w.begin(), w.end());
        if (hi == 0)
            throw std::logic_error("empty power");
        for (std::size_t r = 0; r < a.size(); ++r)
            v[r] = (w[r] * scale + hi - 1) / hi;
    }
    return v;
}
} // namespace

int main() try {
    for (bool slide : {false, true}) {
        auto a = transfer(slide);
        auto v = candidate(a);
        std::cout << a.size() << '\n';
        for (std::size_t i = 0; i < a.size(); ++i) {
            std::cout << v[i];
            for (auto x : a[i])
                std::cout << ' ' << x;
            std::cout << '\n';
        }
    }
    std::cout.flush();
    if (!std::cout)
        throw std::runtime_error("write failed");
} catch (const std::exception &e) {
    std::cerr << e.what() << '\n';
    return 2;
}
