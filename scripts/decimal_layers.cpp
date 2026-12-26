// Check the seams of an arbitrary number of growing blocks.
// Exactly j of the growing high columns are reassigned to low shifts.
// See docs/decimal-ends.md and docs/word-exterior.md for the derivation.
#include "paired_graph.hpp"

namespace {
using namespace paired;

struct Layer : Layout {
    using Row = vector<vector<Move>>;
    const Row *table[max_period];
    unsigned good[max_period + 1]{};
    Word root;
    int pivot = 0;
    std::unordered_map<Word, int, Hash> depth;
    vector<Word> queue;
    int longest = 0, loops = 0;

    Layer(const Rules &r, const string &s, const string &c, int j, bool spaced = false)
        : Layout(r, s, -1, true) {
        require(j > 0 && 2 * j < growth, "invalid seam");
        // H and L have equal field width. Keep the original time order.
        int h = 0;
        for (int i = 0; i < p && j; i++)
            if (mode[i] == H && (!spaced || h++ % 2 == 0)) {
                pivot = i;
                mode[i] = L;
                --j;
            }
        root = neutral(c);
    }

    int unroll(int i) const { return (pivot + i) % p; }

    void emit(int j, int q, Word next, int d) {
        if (j == p) {
            if (next == root && d == 1) {
                ++loops;
                return;
            }
            require(depth.emplace(next, d).second, "seam graph is not a rooted tree");
            require(depth.size() < 4000000, "seam graph too large");
            queue.push_back(next);
            longest = std::max(longest, d);
            return;
        }
        int i = unroll(j);
        for (const Move &e : (*table[j])[q])
            if (good[j + 1] >> e.sum & 1)
                emit(j + 1, e.sum, next | (Word(e.next) << offset[i]), d);
    }

    void expand(Word v, int d) {
        for (int j = 0; j < p; j++) {
            int i = unroll(j);
            table[j] = &col(i).edges[part(v, i)];
        }
        // At L the possible input sum is unique. Obtain it by inspection
        // of the column table and enforce it again at the end of the period.
        int start = -1;
        for (int q = 0; q <= 2 * b - 2; q++)
            if (!(*table[0])[q].empty()) {
                require(start < 0, "ambiguous low shift");
                start = q;
            }
        if (start < 0)
            return;
        good[p] = 1u << start;
        for (int j = p - 1; j >= 0; j--) {
            good[j] = 0;
            for (int q = 0; q <= 2 * b - 2; q++)
                for (const Move &e : (*table[j])[q])
                    if (good[j + 1] >> e.sum & 1)
                        good[j] |= 1u << q;
            if (!good[j])
                return;
        }
        emit(0, start, 0, d + 1);
    }

    void check() {
        depth[root] = 0;
        queue.push_back(root);
        for (size_t i = 0; i < queue.size(); i++)
            expand(queue[i], depth.at(queue[i]));
        require(loops == 1, "missing or ambiguous neutral loop");
        std::cout << bits << " " << std::count(mode.begin(), mode.begin() + p, L) << " "
                  << queue.size() << " " << longest << std::endl;
    }
};
} // namespace

int main(int argc, char **argv) try {
    int b = argc > 1 ? std::stoi(argv[1]) : 10;
    paired::require(b >= 3 && b <= 16 && argc <= 2, "invalid base");
    paired::Rules r(b);
    std::string s, c;
    int j;
    while (std::cin >> s >> c >> j)
        Layer(r, s, c, j, b == 3).check();
    if (!std::cin.eof())
        throw std::runtime_error("invalid input");
    return 0;
} catch (const std::exception &e) {
    std::cerr << e.what() << std::endl;
    return 1;
}
