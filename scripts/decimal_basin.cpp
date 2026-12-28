// All proper ancestors of a positive decimal integer under reverse-and-add.
// A root-to-leaf path records opposite sums, then an optional center digit.
// Histories branch on width growth in order from the target to the source.
// Stream every nonempty graph, not only its count, for Python verification.
#include <algorithm>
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
constexpr int b = 10;
constexpr Id missing = ~Id(0);

// At a cut, q is the unknown opposite sum in the preimage. In its
// image we know the opposite sum x+y. The residue gives x and the
// carry bounds give a small list of possible next cuts.
struct Filter {
    struct Cell {
        int a, c, q;
    };
    int count = 0;
    Cell edges[19]; // at most one choice of y per q at a fixed x+y
};
Filter moves[11][11][2][19];
void init() {
    for (int s : {1, b})
        for (int a = -1; a < s; a++)
            for (int c = 0; c <= 1; ++c)
                for (int q = 0; q < 19; ++q)
                    for (int y = 0; y < b; ++y) {
                        int x = (q + c) % b, t = q + b * a - s * y;
                        if (t < -1 || t >= s)
                            continue;
                        auto &f = moves[s][a + 1][c][x + y];
                        f.edges[f.count++] = {t, (q + c) / b, q};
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
    int width;
    Id root = 0;
    // The first entry of a row is a mask. The other entries pack a child
    // and the sum on its incoming arc. Zero is the empty language.
    Nodes nodes;
    vector<vector<Id>> buffers;
    vector<Id> table, memo;
    explicit Profiles(int w) : width(w), buffers(w + 1), table(4096) {}

    size_t slot(std::span<const Id> row) const {
        std::uint64_t h = 1;
        for (auto i : row)
            h = (h + i) * 0x9e3779b97f4a7c15ULL;
        auto v = (h ^ (h >> 24)) & (table.size() - 1);
        while (table[v] && !std::ranges::equal(nodes[table[v]], row))
            v = (v + 1) & (table.size() - 1);
        return v;
    }
    Id save(const vector<Id> &row) {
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
        if (nodes.size() >= 3000000)
            throw std::runtime_error("profile limit, no decision");
        v = nodes.size();
        nodes.append(row);
        return v;
    }

    // Both end digits are known for a literal output. At most one sum
    // in the two-element interval from the high digit has the low residue.
    void initial(const string &u, int growth) {
        int h = growth ? u[0] - '0' : 0, c = 0;
        vector<int> sums;
        if (h != growth)
            return;
        for (int j = 0; j < width / 2; ++j) {
            int x = u[u.size() - 1 - j] - '0', y = u[growth + j] - '0';
            int z = x - c;
            if (z < y + b * h - 1)
                z += b;
            h = y + b * h - z;
            c = (z + c) / b;
            if (h < 0 || h > 1 || z < 0 || z > 2 * b - 2 || (!j && !z))
                return;
            sums.push_back(z);
        }
        int z = b;
        if (width % 2) {
            z = u[growth + width / 2] - '0' + b * h - c;
            if (z < 0 || z > 2 * b - 2 || z % 2)
                return;
            z /= 2;
            if (width == 1 && !z)
                return;
        } else if (c != h)
            return;
        root = save({1u << z});
        for (int i = int(sums.size()) - 1; i >= 0; --i)
            root = save({0, (root << 5) + sums[i]});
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
        if (n == 0) {
            int z = a + c;
            if (scale == 1 ? (!z && ((row[0] >> b) & 1)) : (0 <= z && z < b && ((row[0] >> z) & 1)))
                result[0] |= 1u << b;
        } else if (n == 1) {
            for (int d = 0; d < b; ++d) {
                int t = 2 * d + a * b + c;
                if (t < 0 || t >= b * scale || (width == 1 && (!d || (scale == b && t < b))))
                    continue;
                if (scale == 1) {
                    if ((row[0] >> t) & 1)
                        result[0] |= 1u << d;
                } else {
                    for (size_t i = 1; i < row.size(); ++i)
                        if (int(row[i] & 31) == t / b + t % b &&
                            (later.nodes[row[i] >> 5][0] >> b & 1))
                            result[0] |= 1u << d;
                }
            }
        } else {
            for (size_t i = 1; i < row.size(); ++i) {
                int sum = row[i] & 31;
                const auto &z = moves[scale][a + 1][c][sum];
                for (int j = 0; j < z.count; j++) {
                    auto [aa, cc, q] = z.edges[j];
                    // A leading overflow is exactly one. Here a=c=0
                    // at the root, so the leading output is (q-aa)/scale.
                    if (n == width && (!q || (scale == b && q - aa != b)))
                        continue;
                    Id child = extend(later, row[i] >> 5, aa, cc, scale, n - 2);
                    if (child)
                        result.push_back((child << 5) | q);
                }
            }
        }
        std::sort(result.begin() + 1, result.end());
        result.erase(std::unique(result.begin() + 1, result.end()), result.end());
        return stored = save(result);
    }

    void prepend(const Profiles &later, int scale) {
        memo.assign(later.nodes.size() * (2 * (scale + 1)), missing);
        root = extend(later, later.root, 0, 0, scale, width);
        vector<Id>().swap(memo);
        vector<Id>().swap(table);
    }
};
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
void basin(const string &target, int through, int depth = 0, const Profiles *later = nullptr) {
    // A bounded run omits both child fields at the limit. It cannot
    // be mistaken for a proof that neither possible child exists.
    if (depth == through)
        return;
    if (depth > 2048)
        throw std::runtime_error("depth limit, no decision");
    int w = later ? later->width : int(target.size());
    for (int g : {0, 1}) {
        Profiles p(w - g);
        if (p.width > 0) {
            if (later)
                p.prepend(*later, g ? b : 1);
            else
                p.initial(target, g);
        }
        if (!p.root) {
            const Id end = 0;
            emit(&end, 1);
            continue;
        }
        stream_graph(p);
        basin(target, through, depth + 1, &p);
    }
}

} // namespace
int main(int argc, char **argv) try {
    int through = -1;
    if (argc == 3 && string(argv[1]) == "--through") {
        through = std::stoi(argv[2]);
        if (through < 1 || through > 64)
            throw std::runtime_error("partial depth out of range");
    } else if (argc != 1)
        throw std::runtime_error("decimal_basin [--through DEPTH]");
    std::ios::sync_with_stdio(false);
    std::cin.tie(nullptr);
    init();
    string x;
    while (std::cin >> x) {
        if (x.size() > 1024 || x[0] == '0' || x.find_first_not_of("0123456789") != string::npos)
            throw std::runtime_error("need 1 to 1024 canonical positive decimal digits");
        basin(x, through);
    }
    if (!std::cin.eof() || !std::cout.flush())
        throw std::runtime_error("DAG stream failure");
} catch (const std::exception &e) {
    std::cerr << e.what() << "\n";
    return 1;
}
