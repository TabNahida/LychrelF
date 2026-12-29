// Find exclusion windows by lifting time-layered graphs in space.
// No temporal period is imposed on the interior columns.
#include "decimal_layers.hpp"

#include <iostream>
#include <string>
#include <string_view>

namespace {
using namespace std;
using namespace decimal_layers;
constexpr string_view growth = "10101001010100101000100010101001001110000111000110000";
constexpr uint64_t first = 5305885243292182, second = 5248738525533459;
constexpr uint64_t letter[2] = {5935502848611793, 5935502848611665};
constexpr uint32_t repeated = 3713813237u;
enum class Kind { low, high, free, rise };

struct Profile {
    static constexpr int depth = 0;
    vector<Id> mask;

    Id allowed(int t, int column) const { return column == 0 ? mask.at(t) : all_sums; }
};

// When all the high bits on flats are prescribed, each initial sum
// determines its successors. In the two high tests the initial sum is
// fixed as well. Low tests always admit every initial sum except nine.
void search(string_view name, Kind kind, int q, int n, int columns, size_t cap) {
    Profile profile;
    Graph graph(n);
    uint32_t bits = repeated;
    auto allowed = [&] {
        check(0 <= q && q <= 18 && q != 9, "invalid first sum");
        return kind == Kind::high ? 1u << q : all_sums ^ (1u << 9);
    };
    profile.mask.push_back(allowed());
    string windows;
    for (int t = 0; t < n; ++t) {
        int pos = t % period;
        int d = growth[pos] == '1' ? 10 : 1;
        auto append = [&](int c) {
            graph.rows[t].edges.push_back({0, 0, Id(encode(d, d * c - 1, c))});
        };
        if (kind == Kind::high) {
            append(q < 9);
            if (d == 1) {
                q = (2 * q + 1 + int(bits >> 31)) % 21;
                bits = (bits << 1) | (bits >> 31);
            } else {
                q = (q + 10) % 20;
            }
        } else if (kind == Kind::low) {
            append(((q == 7 ? first : second) >> (period - pos - 1)) & 1);
        } else {
            for (int choice = 0; choice <= int(pos == 45); ++choice) {
                if (kind == Kind::rise && pos == 45 &&
                    ((t / period == 2 && choice != 0) || (t / period == 3 && choice != 1)))
                    continue;
                append((letter[choice] >> (period - pos - 1)) & 1);
            }
        }
        profile.mask.push_back(allowed());
    }
    for (int i = 0; i < columns; ++i) {
        if (!Lift(graph, profile, i).apply(cap)) {
            check(i + 1 == columns, "unexpected earlier exclusion");
            cout << name << " " << n << " " << columns << windows << "\n";
            return;
        }
        windows += " " + to_string(graph.begin) + " " +
                   to_string(graph.begin + graph.length());
    }
    throw runtime_error("no exclusion");
}
} // namespace

int main() try {
    static_assert(growth.size() == period);
    static_assert((letter[0] ^ letter[1]) == (1ull << 7));
    search("low7", Kind::low, 8, 54, 7, 500000);
    search("high7", Kind::high, 8, 52, 7, 500000);
    search("low13", Kind::low, 7, 200, 13, 74000);
    search("high13", Kind::high, 7, 199, 13, 74000);
    search("mixed", Kind::free, 2, 264, 14, 350000);
    search("rise", Kind::rise, 2, 371, 13, 350000);
    check(bool(cout), "write failed");
} catch (const exception &e) {
    cerr << e.what() << "\n";
    return 1;
}
