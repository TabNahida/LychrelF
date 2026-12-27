// A certificate valid for every strip length, including the finite prefix.
// Reuse the verified carry generator and its independent edge checker.
// The original command line entry is unused here.
#pragma GCC diagnostic push
#pragma GCC diagnostic ignored "-Wreturn-type"
#define main paired_preimages_driver
#include "paired_preimages.cpp"
#undef main
#pragma GCC diagnostic pop

namespace {
void power(const Graph &g, Id numerator, Id denominator, bool weighted) {
    // g is transposed. x is a lower bound on walk counts from the root,
    // divided by a common power of two. All rounding is downwards.
    vector<Wide> x(g.size()), y(g.size());
    x[0] = 1;
    unsigned shift = 0;
    Id maxIn = 0;
    for (Id i = 0; i < g.size(); i++)
        maxIn = std::max(maxIn, g.start[i + 1] - g.start[i]);
    // x < 2^96. Bound (incoming degree * maximum weight * Q)
    // below 2^32 before any multiplication of a walk count.
    check(Wide(5) * maxIn * denominator < Wide(1) << 32, "incoming weight");
    check(numerator && denominator, "rate");
    unsigned n = 0;
    for (unsigned attempt = 0; attempt <= 700; attempt++) {
        Wide big = 0;
        Id bad = 0;
        for (Id i = 0; i < g.size(); i++) {
            Wide sum = 0;
            for (Id h = g.start[i]; h < g.start[i + 1]; h++) {
                Id edge = g.edges[h];
                Id weight = weighted ? 5 - std::abs(int(edge & mask) - 4) : 1;
                sum += x[edge >> 5] * weight;
            }
            y[i] = sum;
            big = std::max(big, sum);
            bad += (sum * denominator < x[i] * numerator);
        }
        check(x[0] > 0, "lost root coordinate");
        // At a fixed length, replacing any entry by a smaller integer
        // preserves the lower bound. Only trim offending entries.
        if (n >= 256 && bad) {
            for (Id i = 0; i < g.size(); i++)
                x[i] = std::min(x[i], (y[i] * denominator) / numerator);
            continue;
        }
        std::cout << n << " " << shift << " " << Nat(x[0] >> 64) << " " << Nat(x[0]) << " " << bad
                  << " " << attempt << "\n";
        if (n % 32 == 0)
            std::cout.flush();
        if (!bad)
            return;
        ++n;
        int drop = 0;
        while ((big >> drop) >= (Wide(1) << 96))
            ++drop;
        if (drop) {
            shift += drop;
            for (auto &v : y)
                v >>= drop;
        }
        x.swap(y);
    }
    throw std::runtime_error("rate not certified");
}
} // namespace
int main(int argc, char **argv) try {
    std::string bits, carries;
    unsigned p, q, w;
    if (!(std::cin >> bits >> carries >> p >> q >> w) || w > 1)
        throw std::invalid_argument("bits carries p q weighted");
    Certificate job{5, bits, carries, 1, false, {}};
    job.validate();
    check(bits.size() <= 18, "time limit");
    Graph g{{0, 1}, {4}, {0}};
    for (size_t i = bits.size(); i-- > 0;)
        Layer(5, bits[i] == '1', carries[i] - '0').prepend(g);
    job.verify_graph(g);
    g.transpose();
    g.check_reachable();
    if (argc == 2 && std::string(argv[1]) == "--graph") {
        // Native binary format for the independent verifier on this host.
        auto dump = [](const auto &items) {
            std::cout.write(reinterpret_cast<const char *>(items.data()),
                            std::streamsize(items.size() * sizeof(items[0])));
        };
        dump(g.key);
        dump(g.start);
        dump(g.edges);
        return std::cout ? 0 : 2;
    }
    check(argc == 1, "usage: quinary_rates [--graph]");
    std::cout << g.size() << " " << g.edges.size() << std::endl;
    power(g, p, q, w);
    return 0;
} catch (const std::exception &e) {
    std::cerr << e.what() << '\n';
    return 1;
}
