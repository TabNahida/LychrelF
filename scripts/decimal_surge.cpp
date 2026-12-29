// Find a potential bounding motion of an extreme run per width gain.
// Each line fixes the leading sum. Within a line the nearest of the
// three exterior sums varies fastest. Python checks the inequalities
// and the exact correspondence with the packed Lean table.
#include <algorithm>
#include <iostream>
#include <stdexcept>
#include <vector>
using namespace std;

namespace {
constexpr int frames = 19 * 19 * 19;
constexpr int count_states = 18 * frames;
struct Rule {
    int source, target, delta;
};

vector<Rule> transitions() {
    vector<Rule> rules;
    rules.reserve(4 * count_states);
    for (int state = 0; state < frames; state++) {
        // Read from just outside the interval toward the first two 18s.
        int q[] = {state / 361, state / 19 % 19, state % 19, 18, 18};
        for (int lead = 1; lead <= 18; lead++)
            for (int h = 0; h < 2; h++)
                for (int u = 0; u < 2; u++) {
                    int grow = (lead + h) / 10;
                    int next = lead % 10 + (grow ? 1 : (lead + h) % 10);
                    int lo[5], hi[6] = {}, a = u, b = 1;
                    for (int i = 0; i < 5; i++) {
                        lo[i] = (q[i] + a) % 10;
                        a = (q[i] + a) / 10;
                    }
                    for (int i = 4; i >= 0; i--) {
                        hi[i + grow] = (q[i] + b) % 10;
                        b = (q[i] + b) / 10;
                    }
                    // A cut may start inside a longer run. Even then we discard one
                    // position on growth, which keeps both boundary rules identical.
                    int loss = grow || lo[3] + hi[3] != 18;
                    int dest = 0;
                    for (int i = loss; i < loss + 3; i++)
                        dest = 19 * dest + lo[i] + hi[i];
                    rules.push_back({(lead - 1) * frames + state, (next - 1) * frames + dest,
                                     3 * loss - 5 * grow});
                }
    }
    return rules;
}

vector<int> potential(const vector<Rule> &rules) {
    vector<int> p(count_states);
    for (;;) {
        bool changed = false;
        for (auto [source, target, delta] : rules) {
            if (p[target] < p[source] + delta) {
                p[target] = p[source] + delta;
                if (p[target] > 6)
                    throw runtime_error("potential exceeds the target span");
                changed = true;
            }
        }
        if (!changed)
            return p;
    }
}
} // namespace

int main() try {
    auto values = potential(transitions());
    for (int i = 0; i < count_states; i++) {
        cout << values[i];
        if ((i + 1) % frames == 0)
            cout << '\n';
    }
    if (!cout)
        throw runtime_error("write failed");
} catch (const exception &e) {
    cerr << e.what() << '\n';
    return 1;
}
