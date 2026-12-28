// Read d h middle, with the six-pair word implicit in base-19 order.
// The "extra" lines are obligations, discharged by decimal_six.py.
// --witnesses checks actual additions independently of the lower bounds.
#include "decimal_prefix_audit.hpp"
#include <map>
namespace {
using namespace std;
using prefix_audit::alphabet;
using prefix_audit::require;
using Byte = unsigned char;
constexpr int count5 = 19 * 19 * 19 * 19 * 19;
struct Replay {
    vector<Byte> a, b;
    int operator()(int code, const string &s, int target) {
        require(!s.empty() && s.size() <= 1024, "witness width");
        int id = code;
        int k = 6 + int(s.size()) - 1;
        bool odd = s.back() != '_';
        int n = 2 * k + odd;
        a.resize(n + target);
        b.resize(n + target);
        if (odd) {
            require(s.back() >= '0' && s.back() <= '9', "center");
            a[k] = s.back() - '0';
        }
        // Deliberately choose the largest legal left digit here. The Python
        // checker chooses the smallest. The first sums must coincide.
        for (int i = k - 1; i >= 0; --i) {
            int v;
            if (i >= 6) {
                size_t q = alphabet.find(s[i - 6]);
                require(q != string_view::npos, "letter");
                v = int(q);
            } else {
                v = code % 19;
                code /= 19;
            }
            a[n - 1 - i] = min(v, 9);
            a[i] = v - a[n - 1 - i];
        }
        require(!code && a[n - 1], "input");
        for (int j = 1; j <= target; ++j) {
            int c = 0;
            for (int i = 0; i < n; ++i) {
                int v = a[i] + a[n - 1 - i] + c;
                c = v >= 10;
                b[i] = v - 10 * c;
            }
            if (c)
                b[n++] = 1;
            a.swap(b);
            int h = 0;
            while (h < n / 2 && a[h] == a[n - 1 - h])
                ++h;
            if ((h == n / 2) != (j == target))
                throw runtime_error("witness at row " + to_string(id));
        }
        return 2 * k + odd;
    }
};
void witnesses() {
    Replay replay;
    array<int, 40> hits{}, gaps{};
    map<int, int> lengths;
    int d, t;
    string s;
    for (int id = count5; id < 19 * count5; id++) {
        require(bool(cin >> d >> t >> s) && 1 <= d && d <= t && t <= 39, "entry");
        int m = replay(id, s, t);
        ++hits[t];
        ++gaps[t - d];
        ++lengths[m];
        if (t >= 39 || t - d >= 31)
            cout << "example " << id << " " << d << " " << t << " " << s << "\n";
    }
    require(!(cin >> s) && cin.eof(), "trailing data");
    for (int j = 0; j < 40; ++j) {
        if (hits[j])
            cout << "hit " << j << " " << hits[j] << "\n";
        if (gaps[j])
            cout << "gap " << j << " " << gaps[j] << "\n";
    }
    for (auto [m, c] : lengths)
        cout << "width " << m << " " << c << "\n";
    require(bool(cout.flush()), "write");
}
} // namespace
int main(int argc, char **argv) try {
    std::ios::sync_with_stdio(false);
    std::cin.tie(nullptr);
    if (argc == 1)
        prefix_audit::Audit<6>().verify();
    else if (argc == 2 && std::string_view(argv[1]) == "--witnesses")
        witnesses();
    else
        throw std::invalid_argument("audit_decimal_six [--witnesses]");
} catch (const std::exception &e) {
    std::cerr << e.what() << "\n";
    return 1;
}
