// Independent breadth-first audit using backward segment tables.
#define main one_run_audit_driver
#include "audit_one_run_frontiers.cpp"
#undef main
#include "audit_decimal_strips.hpp"
#include <set>
#include <string>

namespace {
using std::string;
using std::vector;

string necklace(const string &w) {
    string least = w;
    for (size_t i = 1; i < w.size(); ++i)
        least = std::min(least, w.substr(i) + w.substr(0, i));
    return least;
}

bool repeats(const string &bits, const string &small) {
    if (bits.size() % small.size())
        return false;
    for (size_t i = 0; i < bits.size(); ++i)
        if (bits[i] != small[i % small.size()])
            return false;
    return true;
}

struct Audit {
    Mask steps = 0, hits = 0;
    int max_depth = 0;
    std::set<string> found, cycles;
    Cursor cursor;
    vector<Cursor> aux;
    vector<Key> path;

    // Audit every repeated key, not just depth-first back edges. Use
    // time rotation only for the queue. Test closure in raw labels.
    void ring(const string &word, const Schedule &s, Key origin, Key u, int d) {
        if (!path.empty() && u == origin)
            check_strips::accept(word, growth, path, found);
        if (d > 0) {
            path.push_back(u);
            Cursor &c = aux[d];
            c.next.clear();
            c.expand(u, s);
            for (Key v : c.next)
                ring(word, s, origin, v, d - 1);
            path.pop_back();
        }
    }

    void walk(Mask m, vector<Key> &front) {
        string bits;
        for (int i = 0; i < period; ++i)
            bits += char('0' + (m >> i & 1));
        string w = necklace(bits);
        bool special =
            repeats(w, "01010101") || repeats(w, "00001110001") || repeats(w, "000100010001");
        Schedule raw(m), normal(m);
        raw.turn = 0;
        Cache done;
        if (special) {
            cycles.insert(bits);
            aux.resize(check_strips::limit(growth) + 1);
            done.slots.resize(1u << (period >= 24 ? 23 : 16));
            for (Key &v : front)
                v = normal.normalize(v);
        }
        vector<Key> next;
        for (int depth = 1; !front.empty(); ++depth) {
            if (front.size() > 16000000 || (!special && depth > 5000))
                throw std::runtime_error("audit frontier too large");
            if (!special)
                max_depth = std::max(max_depth, depth);
            steps += front.size();
            next.clear();
            for (Key v : front) {
                cursor.next.clear();
                cursor.expand(v, raw);
                if (cursor.next.empty())
                    continue;
                if (special && done.skip(v)) {
                    ++hits;
                    ring(bits, raw, v, v, int(aux.size()) - 1);
                    continue;
                }
                for (Key y : cursor.next)
                    next.push_back(special ? normal.normalize(y) : y);
            }
            front.swap(next);
        }
    }

    void run() {
        Roots roots;
        roots.find();
        for (auto &[m, q] : roots.groups)
            walk(m, q);
        for (auto &x : cycles)
            std::cout << "R " << x << '\n';
        for (auto &x : found)
            std::cout << "N " << x << '\n';
        std::cout << "E " << period << ' ' << growth << ' ' << roots.groups.size() << ' '
                  << max_depth << ' ' << steps << ' ' << hits << std::endl;
    }
};
} // namespace

int main() try {
    prepare(10);
    while (std::cin >> period >> growth) {
        if (period < 2 || period > 36 || period > 4 * growth || 2 * growth > period ||
            2 * period + 3 * growth >= 128)
            throw std::invalid_argument("period or growth out of range");
        Audit{}.run();
    }
    if (!std::cin.eof())
        throw std::invalid_argument("malformed query");
    return 0;
} catch (const std::exception &e) {
    std::cerr << e.what() << '\n';
    return 1;
}
