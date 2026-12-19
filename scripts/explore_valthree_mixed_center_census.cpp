// Literal retained-width Q enumeration. No inverse-prefix or symbolic-center code is used.
// Input: repeated records b L followed by the L stationary radial sums.
// Output: one machine-readable row per local residual vertex.
#include <cstdint>
#include <iostream>
#include <stdexcept>
#include <vector>

static uint64_t word_hash(const std::vector<int>& a) {
    uint64_t h = 14695981039346656037ULL;
    for (int x : a) {
        for (int j = 0; j < 4; ++j) {
            h ^= static_cast<unsigned char>(static_cast<unsigned>(x) >> (8*j));
            h *= 1099511628211ULL;
        }
    }
    return h;
}

int main() {
    int b, L;
    while (std::cin >> b >> L) {
        if (b < 7 || b > 100000 || L < 3) throw std::runtime_error("unsupported input");
        std::vector<int> S(L);
        for (int& x : S) if (!(std::cin >> x)) throw std::runtime_error("truncated S");
        const int m = b/2;
        for (int initial_width : {3,4}) {
            const int max_t = initial_width == 3 ? 2*m-1 : 2*m-3;
            for (int t = 1; t <= max_t; t += 2) {
                const int delta = t > m;
                int64_t value = initial_width == 3 ? 2LL*t*(b+1)+1 :
                    2LL*t*(b+1)*(b+1)+(2-delta)*1LL*b*b+3+delta;
                std::vector<int> a(initial_width), z, out;
                for (int& x : a) { x = value%b; value /= b; }
                if (value) throw std::runtime_error("initial value does not fit");
                int failure = 0, entry = 0, match3 = -1, match4 = -1;
                uint64_t columns = 0;
                const int earlier = 2*L+3-initial_width, later = earlier+1;
                for (int step = 1; step <= later; ++step) {
                    const int n = a.size();
                    z.resize(n); out.resize(n+1);
                    int c = 0;
                    for (int j = 0; j < n; ++j) {
                        int s = a[j]+a[n-1-j]+c;
                        c = s >= b; z[j] = s-c*b;
                    }
                    columns += n;
                    if (c) { failure = step; break; }
                    c = 1;
                    for (int j = 0; j < n; ++j) {
                        int s = z[j]+z[n-1-j]+c;
                        c = s >= b; out[j] = s-c*b;
                    }
                    columns += n; out[n] = c; a.swap(out);
                    if (static_cast<int>(a.size()) >= 2*L) {
                        int match = 0;
                        while (match < L && a[match]+a[a.size()-1-match] == S[match]) ++match;
                        if (step == earlier) match3 = match;
                        if (step == later) match4 = match;
                        if (match == L) { entry = step; break; }
                    }
                }
                // The first actual S occurrence is retained even outside the predicted horizons.
                std::cout << b << ' ' << initial_width << ' ' << t << ' ' << failure << ' '
                          << entry << ' ' << match3 << ' ' << match4 << ' ' << a.size() << ' '
                          << word_hash(a) << ' ' << columns;
                if (entry) {
                    std::cout << ' ' << (a.size()-2*L);
                    for (size_t j = L; j < a.size()-L; ++j) std::cout << ' ' << a[j];
                }
                std::cout << '\n';
            }
        }
        std::cout.flush();
    }
}
