// Long agreements of decimal ends. See docs/decimal-ends.md.
// Reuse the checked temporal segment tables with a different graph traversal.
#define main one_run_driver
#include "one_run_frontiers.cpp"
#undef main
#include "decimal_strips.hpp"
#include <set>
#include <string>

namespace {
using std::string;
using std::vector;
struct Record {
    Word cut;
    Count epoch;
    int height;
};
struct Frame {
    Word cut;
    int height;
    vector<Word> children;
};
struct Proof {
    Count visits = 0, back = 0;
    int depth = 0;
    std::set<string> recurrent, neutral;
    vector<Record> memo = vector<Record>(1 << 20);
    Count epoch = 0;

    Record &slot(Word v) {
        Count h = Hash{}(v);
        return memo[(h ^ (h >> 31)) & (memo.size() - 1)];
    }

    vector<Word> trail;
    // A quotient back edge ends at v. Close it in raw labels, using
    // every possible length up to the two-block lcm bound.
    void close(vector<Worker> &work, const string &bits, int g, Word start, Word v, int left) {
        trail.push_back(v);
        if (v == start)
            strips::test(bits, g, trail, neutral);
        if (left) {
            auto &w = work[left];
            w.out.clear();
            w.expand(v);
            for (Word y : w.out)
                close(work, bits, g, start, y, left - 1);
        }
        trail.pop_back();
    }

    void scan(const Rules &r, const string &bits) {
        Pattern p(r, bits), group(r, bits);
        p.rotation = 0; // retain the raw targets until the closure test
        Word top = 0;
        for (int j = 0; j < p.g; ++j)
            top |= Word(11 * (1 << (2 * p.span[j] - 1)) - 1) << p.shift[j];
        auto canonical = [&](Word v) {
            return std::min(group.canonical(v), group.canonical(top - v));
        };
        Worker step(p);
        vector<Worker> work;
        int limit = strips::bound(p.g);
        work.reserve(limit);
        for (int i = 0; i < limit; ++i)
            work.emplace_back(p);
        vector<Frame> stack;
        std::unordered_set<Word, Hash> active;
        ++epoch;
        step.expand(0, true);
        if (step.out.empty())
            throw std::logic_error("spurious schedule");
        stack.push_back({0, 0, std::move(step.out)});
        bool cyclic = false;
        while (!stack.empty()) {
            Frame &f = stack.back();
            if (f.children.empty()) {
                if (stack.size() == 1)
                    break;
                int h = f.height;
                active.erase(f.cut);
                slot(f.cut) = {f.cut, epoch, h};
                step.out.swap(f.children);
                stack.pop_back();
                auto &parent = stack.back();
                parent.height = std::max(parent.height, 1 + h);
                continue;
            }
            ++visits;
            Word k = f.children.back();
            f.children.pop_back();
            Word v = canonical(k);
            const auto &old = slot(v);
            if (old.epoch == epoch && old.cut == v) {
                f.height = std::max(f.height, 1 + old.height);
                continue;
            }
            // The exterior root is never in active, even if its
            // numerical encoding coincides with an interior cut.
            step.out.clear();
            step.expand(v);
            if (step.out.empty()) {
                f.height = std::max(f.height, 1);
                continue;
            }
            if (!active.insert(v).second) {
                ++back;
                cyclic = true;
                close(work, bits, p.g, f.cut, k, limit - 1);
                continue;
            }
            stack.push_back({v, 0, {}});
            step.out.swap(stack.back().children);
        }
        if (cyclic)
            recurrent.insert(bits);
        else
            depth = std::max(depth, stack[0].height);
    }
    void run(const Rules &r, int p, int g) {
        visits = back = 0;
        depth = 0;
        recurrent.clear();
        neutral.clear();
        Endpoints e(10, p, g);
        vector<Count> order(e.masks.begin(), e.masks.end());
        std::sort(order.begin(), order.end());
        for (Count m : order) {
            string w;
            for (int i = 0; i < p; ++i)
                w += char('0' + (m >> i & 1));
            scan(r, w);
        }
        for (const auto &w : recurrent)
            std::cout << "R " << w << '\n';
        for (const auto &w : neutral)
            std::cout << "N " << w << '\n';
        std::cout << "E " << p << ' ' << g << ' ' << order.size() << ' ' << depth << ' ' << visits
                  << ' ' << back << std::endl;
    }
};
} // namespace

int main() try {
    Rules rules(10);
    Proof check;
    int p, g;
    while (std::cin >> p >> g) {
        if (p < 2 || p > 36 || p > 4 * g || 2 * g > p || 2 * p + 3 * g >= 128)
            throw std::invalid_argument("period or growth");
        check.run(rules, p, g);
    }
    if (!std::cin.eof())
        throw std::invalid_argument("malformed input");
    return 0;
} catch (const std::exception &e) {
    std::cerr << e.what() << '\n';
    return 1;
}
