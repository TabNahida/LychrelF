// Independent all-base search. Grow the ribbon from its centre and
// compute the radix by symmetric weights. Test a candidate by undoing
// each individual column addition with all four carries prescribed.
#include <algorithm>
#include <array>
#include <cstdint>
#include <iostream>
#include <stdexcept>
#include <vector>
namespace {
using I = std::int64_t;
constexpr int cap = 30;
struct Cost {
    I n, d;
    Cost operator+(Cost x) const { return {n + x.n, d + x.d}; }
};
struct Audit {
    int p, n, m;
    int code[cap]{};
    I w[cap]{};
    std::vector<Cost> weights[cap];
    std::uint64_t count = 0, hits = 0;

    bool valid(I b) {
        I prev = 0;
        w[0] = 1;
        for (int i = 0; i < (n + 1) / 2; ++i) {
            int j = n - 1 - i;
            int high = code[i], low = code[j], in = code[i + 1], bottom = i ? code[j + 1] : 0;
            I end = prev + b * (low & 1) - (bottom & 1);
            I next = end + (in & 1) - b * (high & 1);
            if (next < 0 || next >= b || end < 0 || end > 2 * b - 2)
                return false;
            I a = end;
            for (int bit = 2; bit <= m; bit *= 2) {
                I x = a + b * (int(bool(high & bit)) + int(bool(low & bit))) - int(bool(in & bit)) -
                      int(bool(bottom & bit));
                if (x < 0 || x % 2)
                    return false;
                a = x / 2;
                I H = a + bool(in & bit), L = a + bool(bottom & bit);
                if (a > 2 * b - 2 || (H >= b) != bool(high & bit) || (L >= b) != bool(low & bit))
                    return false;
            }
            prev = a - w[i];
            if (prev < 0 || prev >= b)
                return false;
            if (i == j) {
                if (prev != w[i] || next != w[i + 1])
                    return false;
            } else {
                if (i + 1 == j && prev != next)
                    return false;
                w[i + 1] = next;
                w[j] = prev;
            }
        }
        return true;
    }
    void finish(Cost t) {
        ++count;
        if (!t.d)
            throw std::logic_error("zero denominator");
        if (t.d < 0)
            t = {-t.n, -t.d};
        if (t.n < m * t.d || t.n % t.d)
            return;
        I b = t.n / t.d;
        if (!valid(b))
            return;
        ++hits;
        std::cout << "W " << p << ' ' << n << ' ' << b;
        for (int i = 0; i < n; i++)
            std::cout << ' ' << w[i];
        std::cout << '\n';
    }
    void outward(int i, int fixed, int value, Cost t) {
        if (!i) {
            if ((1 & fixed) == value)
                finish(t);
            return;
        }
        int j = n - 1 - i;
        int free = (2 * m - 1) ^ fixed;
        // Work from inner carries towards the low exterior, allowing
        // separate divergence intervals. At each unequal-bit position
        // both incoming carries must equal their respective outputs.
        for (int extra = free;; extra = (extra - 1) & free) {
            int d = value | extra;
            code[j] = d;
            Cost x = t + weights[j][d];
            int allowed = i + 1 == j ? 0 : (d ^ code[i + 1]);
            // At i=1 the next recursion already knows code[0]=1.
            // A differing bit requires d to match that code both there
            // and in the lower adjacent bit (when present). Discard those
            // impossible choices before enumerating subsets of allowed.
            if (i == 1) {
                int wrong = d ^ 1;
                allowed &= ~(wrong | (wrong << 1));
            }
            for (int diff = allowed;; diff = (diff - 1) & allowed) {
                int a = d ^ diff;
                int need = diff | (diff >> 1);
                // The sum after unequal carries is again b-1.
                if (!((a ^ code[i + 1]) & need)) {
                    code[i] = a;
                    outward(i - 1, need, d & need, x + weights[i][a]);
                }
                if (!diff)
                    break;
            }
            if (!extra)
                break;
        }
    }
    void run(int delay, int width) {
        if (delay < 2 || delay > 14 || width < 2 || width > cap || delay * (width - 2) > 56 ||
            (delay - 1) * ((width + 1) / 2 + 1) > 52)
            throw std::invalid_argument("unsupported job");
        p = delay;
        n = width;
        m = 1 << (p - 1);
        int d = (n - 1) / 2;
        I v[cap]{};
        I unit = 1;
        for (int j = 0; j < d; j++)
            unit *= m;
        int k = d;
        if (n % 2) {
            v[d] = 2 * unit;
            v[d - 1] = v[d + 1] = unit / m;
            --k;
        } else
            v[d] = v[d + 1] = unit;
        for (int i = k - 1; i >= 0; i--) {
            if (v[i + 1] % m)
                throw std::logic_error("nonintegral weight");
            v[i] = v[n - 1 - i] = v[i + 1] / m - v[i + 2];
        }
        code[0] = code[n - 1] = 1;
        Cost start{2 * m * v[0], v[0]};
        for (int i = 1; i < n - 1; i++)
            for (int z = 0; z < 2 * m; z++)
                weights[i].push_back({v[i - 1] * (z >> 1) + v[i] * m * (z & 1),
                                      v[i] * (z >> 1) + v[i + 1] * m * (z & 1)});
        if (n % 2) {
            for (int a = 0; a < 2 * m; a++) {
                code[d] = a;
                outward(d - 1, 0, 0, start + weights[d][a]);
            }
        } else
            outward(d, 0, 0, start);
        std::cout << "Z " << p << ' ' << n << ' ' << count << ' ' << hits << '\n' << std::flush;
    }
};
} // namespace
int main() {
    int p, d;
    try {
        while (std::cin >> p) {
            if (!(std::cin >> d))
                return 2;
            Audit().run(p, d);
        }
    } catch (std::exception const &e) {
        std::cerr << e.what() << '\n';
        return 2;
    }
    return std::cin.eof() ? 0 : 2;
}
