// Preimages of a fixed base-five center. Keep the surrounding phase
// and carry at the prescribed cut. A path specifies opposite sums from
// outside in, and ends with one central digit or the empty gap.
#include <algorithm>
#include <bit>
#include <cstdint>
#include <iostream>
#include <span>
#include <stdexcept>
#include <string>
#include <vector>

namespace {
using Id = std::uint32_t;
using std::string;
using std::vector;
constexpr int b = 5;
constexpr Id missing = ~Id(0);

// At a cut, q is the unknown opposite sum in the preimage. In its
// image we know the opposite sum x+y. The residue gives x and the
// carry bounds give a small list of possible next cuts.
struct Filter {
    struct Cell {
        int a, c, q;
    };
    int count = 0;
    Cell edges[9]; // at most one choice of y per q at a fixed x+y
};
Filter moves[6][6][2][9];
void init() {
    for (int s : {1, 5})
        for (int a = -1; a < s; a++)
            for (int c = 0; c <= 1; ++c)
                for (int q = 0; q < 9; ++q)
                    for (int y = 0; y < 5; ++y) {
                        int x = (q + c) % 5, t = q + 5 * a - s * y;
                        if (t < -1 || t >= s)
                            continue;
                        auto &f = moves[s][a + 1][c][x + y];
                        f.edges[f.count++] = {t, (q + c) / 5, q};
                    }
}

// Pack the rows contiguously. A reverse layer can contain millions of
// nodes. Only the completed layer is ever read during recursive descent.
struct Nodes {
    vector<Id> off{0, 1}, raw{0};
    auto size() const { return off.size() - 1; }
    std::span<const Id> operator[](int k) const {
        return {raw.data() + off[k], off[k + 1] - off[k]};
    }
    void append(const vector<Id> &row) {
        if (raw.size() + row.size() > missing)
            throw std::runtime_error("edge storage limit, no decision");
        raw.insert(raw.end(), row.begin(), row.end());
        off.push_back(static_cast<Id>(raw.size()));
    }
};
struct Profiles {
    int budget;
    // Centers allow padding on both sides. The separate complete-numeral
    // mode requires canonical input and output at the outermost cut.
    bool full = false, strip = false;
    int endHigh = 0, endLow = 0;
    Id cap = 12000000;
    vector<int> sizes;
    int width;
    Id root = 0;
    // The first entry of a row is a mask. The other entries pack a child
    // and the sum on its incoming arc. Zero is the empty language.
    Nodes nodes;
    vector<vector<Id>> buffers;
    vector<Id> table, memo;
    explicit Profiles(int w, int bound = 0)
        : budget(bound), sizes(w + 1), width(w), buffers(w + 1), table(4096) {}

    size_t slot(std::span<const Id> row) const {
        std::uint64_t h = 1;
        for (auto i : row)
            h = (h + i) * 0x9e3779b97f4a7c15ULL;
        auto v = (h ^ (h >> 24)) & (table.size() - 1);
        while (table[v] && !std::ranges::equal(nodes[table[v]], row))
            v = (v + 1) & (table.size() - 1);
        return v;
    }
    Id save(const vector<Id> &row, int n = 0) {
        if (!row[0] && row.size() == 1)
            return 0;
        if (3 * nodes.size() >= 2 * table.size()) {
            table.assign(2 * table.size(), 0);
            for (Id i = 1; i < nodes.size(); ++i)
                table[slot(nodes[i])] = i;
        }
        auto &v = table[slot(row)];
        if (v)
            return v;
        // With a positive budget the search is only a source of witnesses.
        // Keep the first 'budget' distinct continuations of each width.
        // Reusing a previously saved node does not spend more capacity.
        if (budget && n && sizes[n] >= budget)
            return 0;
        ++sizes[n];
        if (nodes.size() >= cap)
            throw std::runtime_error("profile limit, no decision");
        v = nodes.size();
        nodes.append(row);
        return v;
    }

    // Both end digits are known for a literal output. At most one sum
    // in the two-element interval from the high digit has the low residue.
    void initial(const string &u, int growth, int a, int c) {
        int h = growth ? u[0] - '0' - a : -a;
        vector<int> sums;
        if (h < 0 || h > 1 || (full && h != growth))
            return;
        for (int j = 0; j < width / 2; ++j) {
            int x = u[u.size() - 1 - j] - '0', y = u[growth + j] - '0';
            int z = x - c;
            if (z < y + b * h - 1)
                z += b;
            h = y + b * h - z;
            c = (z + c) / b;
            if (h < 0 || h > 1 || z < 0 || z > 2 * b - 2 || (full && !j && !z))
                return;
            sums.push_back(z);
        }
        int z = b;
        if (width % 2) {
            z = u[growth + width / 2] - '0' + b * h - c;
            if (z < 0 || z > 2 * b - 2 || z % 2)
                return;
            z /= 2;
            if (full && width == 1 && !z)
                return;
        } else if (c != h)
            return;
        root = save({1u << z});
        for (int i = int(sums.size()) - 1; i >= 0; --i)
            root = save({0, (root << 4) + sums[i]});
    }

    // S(X)+a*b^|X|+c=[Y] with |Y|-|X|=log_b(scale). A nonempty
    // layer consumes one opposite sum from Y and adds one to X.
    Id extend(const Profiles &later, Id v, int a, int c, int scale, int n) {
        Id &stored = memo[2 * (scale + 1) * v + 2 * (a + 1) + c];
        if (stored != missing)
            return stored;
        const auto &row = later.nodes[v];
        auto &result = buffers[n];
        result.resize(1);
        result[0] = 0;
        if (n == 0 && strip) {
            if (a == endHigh && c == endLow && row[0] == (1u << b))
                result[0] = 1u << b;
        } else if (n == 0) {
            int z = a + c;
            if (scale == 1 ? (!z && ((row[0] >> b) & 1)) : (0 <= z && z < b && ((row[0] >> z) & 1)))
                result[0] |= 1u << b;
        } else if (n == 1) {
            for (int d = 0; d < b; ++d) {
                int t = 2 * d + a * b + c;
                if (t < 0 || t >= b * scale ||
                    (full && width == 1 && (!d || (scale == b && t < b))))
                    continue;
                if (scale == 1) {
                    if ((row[0] >> t) & 1)
                        result[0] |= 1u << d;
                } else {
                    for (size_t i = 1; i < row.size(); ++i)
                        if (int(row[i] & 15) == t / b + t % b &&
                            (later.nodes[row[i] >> 4][0] >> b & 1))
                            result[0] |= 1u << d;
                }
            }
        } else {
            for (size_t i = 1; i < row.size(); ++i) {
                int sum = row[i] & 15;
                const auto &z = moves[scale][a + 1][c][sum];
                for (int j = 0; j < z.count; j++) {
                    auto [aa, cc, q] = z.edges[j];
                    // A leading overflow is exactly one. Here a=c=0
                    // at the root, so the leading output is (q-aa)/scale.
                    if (full && n == width && (!q || (scale == b && q - aa != b)))
                        continue;
                    Id child = extend(later, row[i] >> 4, aa, cc, scale, n - 2);
                    if (child)
                        result.push_back((child << 4) | q);
                }
            }
        }
        std::sort(result.begin() + 1, result.end());
        result.erase(std::unique(result.begin() + 1, result.end()), result.end());
        return stored = save(result, n);
    }

    void prepend(const Profiles &later, int scale, int a, int c) {
        memo.assign(later.nodes.size() * (2 * (scale + 1)), missing);
        root = extend(later, later.root, a, c, scale, width);
        vector<Id>().swap(memo);
        vector<Id>().swap(table);
    }

    string example() const {
        string high, low;
        Id v = root;
        while (nodes[v].size() > 1) {
            Id edge = nodes[v][1];
            int sum = edge & 15, d = std::max(int(full && high.empty()), sum - b + 1);
            high += char('0' + d);
            low += char('0' + sum - d);
            v = edge >> 4;
        }
        if (width % 2)
            high += char('0' + std::countr_zero(nodes[v][0]));
        std::reverse(low.begin(), low.end());
        return high + low;
    }
};

void search(const string &bits, const string &carries, int phase, const string &word, int depth) {
    int n = word.size(), p = bits.size();
    if (!p || p > 128 || bits.size() != carries.size() ||
        (bits + carries).find_first_not_of("01") != string::npos || phase < 0 || phase >= p ||
        n > 4096 || word.find_first_not_of("01234") != string::npos || depth < 1 || depth > 4096)
        throw std::invalid_argument("invalid entrance job");
    Profiles current(0);
    for (int t = 1; n > 0 && t <= depth; t++) {
        phase = (phase + p - 1) % p;
        int growth = bits[phase] - '0', c = carries[phase] - '0', scale = growth ? b : 1;
        n -= growth;
        Profiles prev(n);
        if (t == 1)
            prev.initial(word, growth, scale * c - 1, c);
        else
            prev.prepend(current, scale, scale * c - 1, c);
        if (!prev.root)
            break;
        std::cout << t << " " << phase << " " << n << " " << prev.example() << "\n";
        current = std::move(prev);
    }
    std::cout << "END" << std::endl;
}

// Move the two cuts outwards. The previously fixed pair becomes part
// of the center, with only its sum constrained. Any split has exactly
// the same contribution to the next addition. The new high offset a
// and low carry c are computed from the remaining fixed ends in Python.
void expand() {
    int budget, depth;
    string word;
    if (!(std::cin >> budget >> depth >> word) || budget <= 0 || depth < 1 || depth > 4096 ||
        word.size() > 4096 || word.find_first_not_of("01234") != string::npos)
        throw std::invalid_argument("invalid expansion job");
    Profiles current(0);
    int n = word.size();
    for (int t = 1; t <= depth; ++t) {
        int growth, a, c, pair;
        if (!(std::cin >> growth >> a >> c >> pair) || growth < 0 || growth > 1 || c < 0 || c > 1 ||
            a < -1 || a >= (growth ? b : 1) || pair < -1 || pair > 2 * b - 2 ||
            (t == 1 && pair >= 0))
            throw std::invalid_argument("invalid expansion boundary");
        if (pair >= 0) {
            Id id = current.nodes.size();
            current.nodes.append({0, (current.root << 4) + Id(pair)});
            current.root = id;
            n += 2;
        }
        n -= growth;
        if (n < 0 || n > 4096)
            throw std::invalid_argument("invalid expanded width");
        Profiles prev(n, budget);
        if (t == 1)
            prev.initial(word, growth, a, c);
        else
            prev.prepend(current, growth ? b : 1, a, c);
        if (!prev.root)
            throw std::runtime_error("no witness retained at depth " + std::to_string(t));
        std::cout << t << " " << prev.example() << '\n';
        current = std::move(prev);
    }
    if (std::cin >> word)
        throw std::invalid_argument("extra expansion data");
}

// Stream two branches in order (same width, then one digit shorter).
// A zero width means that branch is empty. Nonempty branches export the
// lossless postorder DAG for arbitrary-precision counting, then their
// children. A limit raises an error and never closes the stream normally.
void emit(const Id *data, size_t n) {
    std::cout.write(reinterpret_cast<const char *>(data), n * sizeof(Id));
    if (!std::cout)
        throw std::runtime_error("DAG output failed");
}
void stream_graph(const Profiles &p) {
    const Id header[] = {Id(p.width), p.root, Id(p.nodes.size()), Id(p.nodes.raw.size())};
    emit(header, 4);
    emit(p.nodes.off.data(), p.nodes.off.size());
    emit(p.nodes.raw.data(), p.nodes.raw.size());
}
void basin(const string &target, int depth = 0, const Profiles *later = nullptr) {
    if (depth > 2048)
        throw std::runtime_error("depth limit, no decision");
    int w = later ? later->width : int(target.size());
    for (int g : {0, 1}) {
        Profiles p(w - g);
        p.full = true;
        if (p.width > 0) {
            if (later)
                p.prepend(*later, g ? b : 1, 0, 0);
            else
                p.initial(target, g, 0, 0);
        }
        if (!p.root) {
            const Id end = 0;
            emit(&end, 1);
            continue;
        }
        stream_graph(p);
        basin(target, depth + 1, &p);
    }
}

// Follow a specified history with unrestricted ends. As in --expand, a
// positive per-width budget discards continuations. Recheck every witness.
void history(bool prefixes) {
    string word, bits;
    int budget;
    if (!(std::cin >> word >> bits >> budget) || word.size() > 4096 || word[0] == '0' ||
        word.find_first_not_of("01234") != string::npos || bits.size() > 4096 ||
        bits.find_first_not_of("01") != string::npos || budget <= 0)
        throw std::invalid_argument("invalid history");
    int w = word.size();
    Profiles r(0);
    for (size_t i = 0; i < bits.size(); ++i) {
        int g = bits[i] - '0';
        w -= g;
        if (w <= 0)
            throw std::invalid_argument("nonpositive input width");
        Profiles p(w, budget);
        p.cap = 96000000;
        p.full = true;
        if (i)
            p.prepend(r, g ? b : 1, 0, 0);
        else
            p.initial(word, g, 0, 0);
        if (!p.root)
            throw std::runtime_error("lost history at depth " + std::to_string(i + 1));
        r = std::move(p);
        if (prefixes || i + 1 == bits.size())
            std::cout << r.example() << '\n';
    }
}

// Two fixed cuts bound a strip of opposite sums. At the inner edge
// require the prescribed carries instead of closing at the center.
void segment(bool audit) {
    string sums;
    int depth, budget;
    while (std::cin >> sums) {
        if (!(std::cin >> depth >> budget) || sums.empty() || sums.size() > 2048 ||
            sums.find_first_not_of("012345678") != string::npos || depth < 1 || depth > 256 ||
            budget < 0)
            throw std::invalid_argument("invalid strip");
        struct Cut {
            int g, a, c, h, d;
        };
        vector<Cut> rows(depth);
        for (auto &[g, a, c, h, d] : rows)
            if (!(std::cin >> g >> a >> c >> h >> d) || (g != 0 && g != 1) || a < -1 ||
                a >= (g ? 5 : 1) || h < -1 || h >= (g ? 5 : 1) || c < 0 || c > 1 || d < 0 || d > 1)
                throw std::invalid_argument("invalid cuts");
        const int w = 2 * int(sums.size());
        Profiles r(w);
        r.root = r.save({1u << b});
        for (auto it = sums.rbegin(); it != sums.rend(); ++it)
            r.root = r.save({0, (r.root << 4) + Id(*it - '0')});
        if (audit)
            stream_graph(r);
        for (int k = depth; k-- > 0;) {
            auto [g, a, c, h, d] = rows[k];
            Profiles p(w, budget);
            p.strip = true;
            p.endHigh = h;
            p.endLow = d;
            p.prepend(r, g ? b : 1, a, c);
            if (!p.root)
                throw std::runtime_error("no retained strip");
            if (audit || !k)
                stream_graph(p);
            r = std::move(p);
        }
    }
    if (!std::cin.eof())
        throw std::invalid_argument("truncated strip");
}
} // namespace

int main(int argc, char **argv) try {
    init();
    if (argc == 2 && string(argv[1]) == "--expand") {
        expand();
        return 0;
    }
    if (argc == 2 && (string(argv[1]) == "--strips" || string(argv[1]) == "--audit-strips")) {
        segment(string(argv[1]) == "--audit-strips");
        return 0;
    }
    if (argc == 2 && (string(argv[1]) == "--history" || string(argv[1]) == "--prefixes")) {
        history(string(argv[1]) == "--prefixes");
        return 0;
    }
    if (argc == 2 && string(argv[1]) == "--basin") {
        string target;
        while (std::cin >> target) {
            if (target.size() > 4096 || target[0] == '0' ||
                target.find_first_not_of("01234") != string::npos)
                throw std::invalid_argument("positive quinary target required");
            basin(target);
        }
        if (!std::cin.eof())
            throw std::invalid_argument("invalid target stream");
        return 0;
    }
    if (argc != 1)
        throw std::invalid_argument(
            "usage: quinary_entrance "
            "[--expand|--history|--prefixes|--basin|--strips|--audit-strips]");
    string bits, carries, word;
    int phase, depth;
    while (std::cin >> bits) {
        if (!(std::cin >> carries >> phase >> word >> depth))
            throw std::invalid_argument("incomplete job");
        search(bits, carries, phase, word, depth);
    }
    if (!std::cin.eof())
        throw std::runtime_error("invalid input");
} catch (const std::exception &e) {
    std::cerr << e.what() << '\n';
    return 1;
}
