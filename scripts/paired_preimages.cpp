// Weighted paths into a neutral strip. See docs/paired-preimages.md.
// Build with xmake -b paired_preimages.
// Input rows: base, overflow bits and carries in chronological order,
// and a proposed lower growth factor in thousandths.
// --roots appends the number of fixed outer sums and their values.
// This mode counts different first images and seeks a closed walk
// whose initial sums forbid every two-step ancestor of these images.
#include <algorithm>
#include <array>
#include <bit>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <limits>
#include <set>
#include <stdexcept>
#include <string>
#include <vector>

using Id = std::uint32_t;
using Nat = std::uint64_t;
using Wide = __uint128_t;
using std::vector;
constexpr Id mask = 31;
constexpr Id max_states = 40000000;
constexpr Nat scale = 1000;

void check(bool ok, const char* failure) {
    if (!ok) throw std::runtime_error(failure);
}

Id pack(Id destination, Id sum) {
    check(destination < max_states && sum <= mask, "edge encoding");
    return (destination << 5) | sum;
}

// Adjacency in compressed sparse row format. Vertex zero is the only
// initial and accepting state. A key encodes every temporal cut.
struct Graph {
    vector<Id> start, edges;
    vector<Nat> key;

    Id size() const { return key.size(); }

    void transpose() {
        vector<Id> offsets(size()+1);
        vector<Id> rev(edges.size());
        for (Id a : edges) ++offsets[1+(a>>5)];
        for (Id j=0; j<size(); ++j) offsets[j+1] += offsets[j];
        for (Id j=size(); j-- > 0;) {
            for (Id k=start[j]; k<start[j+1]; ++k) {
                Id a = edges[k];
                rev[--offsets[1+(a>>5)]] = pack(j, a & mask);
            }
        }
        for (Id j=0; j<size(); ++j) offsets[j] = offsets[j+1];
        offsets[size()] = edges.size();
        start.swap(offsets);
        edges.swap(rev);
    }

    void check_reachable() const {
        vector<unsigned char> seen(size());
        vector<Id> queue{0};
        seen[0] = 1;
        for (Id j=0; j<queue.size(); ++j) {
            Id u = queue[j];
            for (Id k=start[u]; k<start[u+1]; ++k) {
                Id v = edges[k] >> 5;
                if (!seen[v]) {
                    seen[v] = 1;
                    queue.push_back(v);
                }
            }
        }
        check(queue.size() == size(), "connectivity");
    }
};

struct Layer {
    // Encode beta as the low bit. In O the upper field is -alpha,
    // in H it is alpha+1. Index moves by the sum in the output word.
    using Table = std::array<std::array<vector<Id>, 31>, 34>;
    Table out, in;
    Id radix, root;

    Layer(int b, bool growth, int c) {
        radix = growth ? 2*b+2 : 4;
        root = c+2*(growth ? b*c : 1-c);
        for (Id u=0; u<radix; ++u) {
            int carry = u & 1, z = u >> 1;
            for (int q=0; q<=2*b-2; ++q) {
                int C = (q+carry)/b, x = (q+carry)%b;
                for (int bit : {0, 1}) {
                    int Z = growth ? q-b*bit+1 : bit;
                    int y = growth ? z-1+bit : q+bit-b*z;
                    if (Z<0 || Z>b || y<0 || y>=b) continue;
                    Id v = C+2*Z;
                    out[u][x+y].push_back(pack(v, q));
                    in[v][x+y].push_back(pack(u, q));
                }
            }
        }
    }

    // Prepend one time step and keep the component of the neutral cut.
    void prepend(Graph& g) const {
        check(Nat(g.size())*radix <= 500000000, "product limit");
        Id n = g.size()*radix;
        auto visit = [&](Id v, const Table& links, auto&& put) {
            Id j = v/radix, u = v%radix;
            for (Id h=g.start[j]; h<g.start[j+1]; ++h) {
                Id a = g.edges[h];
                for (Id r : links[u][a & mask]) {
                    put((a>>5)*radix+(r>>5), r & mask);
                }
            }
        };
        vector<Id> queue{root};
        vector<unsigned char> mark(n);
        mark[root] = 1;
        for (Id i=0; i<queue.size(); ++i) {
            visit(queue[i], out, [&](Id v, Id) {
                if (!mark[v]) {
                    mark[v] = 1;
                    queue.push_back(v);
                }
            });
        }
        g.transpose();
        queue.resize(1);
        mark[root] = 2;
        for (Id i=0; i<queue.size(); ++i) {
            check(queue.size() <= max_states, "component limit");
            visit(queue[i], in, [&](Id v, Id) {
                if (mark[v] == 1) {
                    mark[v] = 2;
                    queue.push_back(v);
                }
            });
        }
        g.transpose();
        vector<unsigned char>().swap(mark);
        vector<Id> id(n);
        Graph result;
        for (Id i=0; i<queue.size(); ++i) {
            Id v = queue[i];
            id[v] = i+1;
            Wide value = Wide(g.key[v/radix])*radix + (v%radix);
            check(value <= std::numeric_limits<Nat>::max(), "cut encoding");
            result.key.push_back(Nat(value));
        }
        result.edges.reserve(4*queue.size());
        result.start.push_back(0);
        for (Id u : queue) {
            visit(u, out, [&](Id v, Id q) {
                if (id[v]) result.edges.push_back(pack(id[v]-1, q));
            });
            check(result.edges.size() < 1000000000, "edge limit");
            result.start.push_back(result.edges.size());
        }
        std::swap(g, result);
    }
};

// Suppose a predecessor of a start existed. Its length would be the
// same as the start's or one digit shorter. Track both sets of possible
// high offsets and low carries. A sum is read from the START, so the
// opposite digits of the hypothetical predecessor are unknown.
struct Inverse {
    std::array<std::array<Nat, 31>, 38> next{};
    static constexpr Nat initial = (Nat(1)<<2) | (Nat(1)<<6);

    explicit Inverse(int b) {
        for (int s : {1, b}) {
            auto state = [s](int a, int c) { return (s==1 ? 0 : 4)+2*(a+1)+c; };
            for (int a=-1; a<s; ++a)
                for (int c : {0, 1})
                    for (int q=0; q<=2*b-2; ++q)
                        for (int y=0; y<b; ++y) {
                            int x = (q+c)%b, h = q+b*a-s*y;
                            if (-1<=h && h<s)
                                next[state(a,c)][x+y] |= Nat(1)<<state(h,(q+c)/b);
                        }
        }
    }

    Nat read(Nat active, int sum) const {
        Nat after = 0;
        for (; active; active &= active-1)
            after |= next[std::countr_zero(active)][sum];
        return after;
    }
};

// Vertex IDs in the final layer are assigned by a backward breadth-first
// traversal from zero. A smaller successor always exists away from zero.
// Only the output sum list matters. Python independently verifies the
// closed walk, the inverse obstruction and the width of the fixed shell.
vector<Id> obstruction(const Graph& g, int b, const vector<int>& outer) {
    Inverse inverse(b);
    Nat start = Inverse::initial;
    for (int q : outer) start = inverse.read(start,q);
    struct Node { Id vertex, previous, sum; Nat possible; };
    vector<Node> queue{{0,0,0,start}};
    std::set<std::pair<Id,Nat>> seen{{0,start}};
    for (Id i=0; i<queue.size(); ++i) {
        const auto u = queue[i];
        if (!u.possible) {
            vector<Id> result;
            for (Id j=i; j; j=queue[j].previous) result.push_back(queue[j].sum);
            std::reverse(result.begin(), result.end());
            for (Id v=u.vertex; v; ) {
                check(g.start[v]<g.start[v+1], "no edge back to root");
                Id a = g.edges[g.start[v]]; // sorted by destination, then label
                check((a>>5)<v, "missing descending edge");
                result.push_back(a & mask);
                v = a>>5;
            }
            return result;
        }
        for (Id j=g.start[u.vertex]; j<g.start[u.vertex+1]; ++j) {
            Id edge = g.edges[j], v = edge>>5, q = edge & mask;
            Nat possible = inverse.read(u.possible, q);
            if (!seen.emplace(v, possible).second) continue;
            check(queue.size()<2000000, "inverse search limit, no decision");
            queue.push_back({v,i,q,possible});
        }
    }
    throw std::runtime_error("no obstruction in this graph");
}

// Independent positive-certificate checks. Reconstruct each edge directly
// from the integer coefficient equations, with no reference to Layer.
// A valid subgraph alone suffices for the lower bound.
struct Certificate {
    int base;
    std::string bits, carries;
    Nat target;
    bool images = false;
    vector<int> outer;

    int multiplicity(int q) const { return images ? 1 : base-std::abs(q-base+1); }

    void validate() const {
        check(2<=base && base<=16, "base");
        check(!bits.empty() && bits.size()==carries.size(), "time window");
        check((bits+carries).find_first_not_of("01")==std::string::npos, "labels");
        check(target>0 && target<=Nat(base*base)*scale, "target");
    }

    Nat verify_graph(Graph& g) const {
        auto keys = g.key;
        std::sort(keys.begin(), keys.end());
        check(std::adjacent_find(keys.begin(), keys.end()) == keys.end(), "aliased cut");
        Nat root = g.key[0];
        for (size_t i=0; i<bits.size(); ++i) {
            int t = bits[i]=='1' ? base : 1;
            Id radix = t==1 ? 4 : 2*(t+1);
            int c = carries[i]-'0';
            int alpha = t==1 ? -int((root%radix)>>1) : int((root%radix)>>1)-1;
            check(int(root & 1)==c && alpha==t*c-1, "neutral cut");
            root /= radix;
        }
        check(!root, "neutral key");
        bool loop = false;
        Nat row_bound = 0;
        for (Id i=0; i<g.size(); ++i) {
            auto first = g.edges.begin()+g.start[i], last = g.edges.begin()+g.start[i+1];
            std::sort(first, last);
            check(std::adjacent_find(first, last) == last, "duplicate edge");
            Nat weight = 0;
            for (auto it=first; it!=last; ++it) {
                Id j = *it >> 5;
                int q = *it & mask;
                check(j<g.size() && q<=2*base-2, "label range");
                loop |= !i && !j && q==base-1;
                weight += multiplicity(q);
                Nat s = g.key[i], t = g.key[j];
                for (char bit : bits) {
                    int u = bit=='1' ? base : 1;
                    int radix = u==1 ? 4 : 2*(base+1);
                    auto alpha = [&](Nat k) {
                        int z = (k%radix)>>1;
                        return u==1 ? -z : z-1;
                    };
                    int x = q+int(s&1)-base*int(t&1);
                    int high = q+base*alpha(s)-alpha(t);
                    check(0<=x && x<base && high>=0 && high<base*u && high%u==0,
                          "column identity");
                    q = x+high/u;
                    s /= radix;
                    t /= radix;
                }
                check(!s && !t && q==base-1, "final sum");
            }
            row_bound = std::max(row_bound, weight);
        }
        check(loop, "missing neutral edge");
        g.check_reachable();
        return row_bound;
    }

    // Scale by powers of two. The rounding is only a way to find a
    // vector. The proof tests every coordinate again with exact products.
    vector<Nat> witness(const Graph& g, Nat row_bound, int& iterations) const {
        int bits_kept = 64-std::bit_width(row_bound);
        check(bits_kept>=32, "insufficient arithmetic range");
        vector<Nat> w(g.size(), Nat(1)<<(bits_kept-1)), y(g.size());
        for (iterations=1; iterations<=2048; ++iterations) {
            Nat peak = 0;
            bool sufficient = true;
            for (Id i=0; i<g.size(); ++i) {
                Nat value = 0;
                for (Id k=g.start[i]; k<g.start[i+1]; ++k) {
                    Id a = g.edges[k];
                    value += w[a>>5]*multiplicity(a & mask);
                }
                peak = std::max(peak, value);
                y[i] = value;
                if (sufficient && Wide(value)*scale < Wide(target)*w[i]) sufficient = false;
            }
            if (sufficient) return w;
            check(peak>0, "zero test vector");
            // After power iteration, a few tiny coordinates can still
            // violate the bound due to rounding. Lower only the offending
            // entries, then test *all* rows again. Never accept a zero vector.
            if (iterations>=1024) {
                for (Id i=0; i<g.size(); ++i)
                    if (Wide(y[i])*scale < Wide(target)*w[i])
                        w[i] = Nat(Wide(y[i])*scale/target);
                continue;
            }
            int shift = int(std::bit_width(peak))-bits_kept;
            for (Id i=0; i<g.size(); ++i)
                w[i] = shift>=0 ? y[i]>>shift : y[i]<<-shift;
        }
        throw std::runtime_error("no witness within iteration limit");
    }

    void run() const {
        validate();
        Graph g{{0, 1}, {Id(base-1)}, {0}};
        for (size_t i=bits.size(); i-- > 0;) {
            Layer layer(base, bits[i]=='1', carries[i]-'0');
            layer.prepend(g);
        }
        Nat bound = verify_graph(g);
        vector<Id> block;
        if (images) block = obstruction(g,base,outer);
        int iterations;
        vector<Nat> w = witness(g, bound, iterations);
        g.transpose();
        g.check_reachable();
        // Scatter on reversed edges and count ordered digit splits
        // from the interval of allowed high digits.
        vector<Wide> y(g.size());
        for (Id j=0; j<g.size(); ++j) {
            for (Id i=g.start[j]; i<g.start[j+1]; ++i) {
                Id a = g.edges[i];
                int q = a & mask;
                int ways = images ? 1 : 1+std::min(q, base-1)-std::max(0, q+1-base);
                y[a>>5] += Wide(ways)*w[j];
            }
        }
        Nat positive = 0, least = std::numeric_limits<Nat>::max();
        for (Id i=0; i<g.size(); ++i) {
            check(y[i]*scale >= Wide(target)*w[i], "failed inequality");
            if (w[i]) {
                ++positive;
                least = std::min(least, Nat(y[i]*scale/w[i]));
            }
        }
        check(positive, "empty support");
        std::cout << base << ' ' << bits << ' ' << carries << ' ' << target
                  << ' ' << g.size() << ' ' << g.edges.size() << ' ' << bound
                  << ' ' << iterations << ' ' << positive << ' ' << w[0]
                  << ' ' << least;
        // Compare short root returns with literal integer additions.
        std::fill(w.begin(), w.end(), 0);
        w[0] = 1;
        for (int length=1; length<=4; ++length) {
            std::fill(y.begin(), y.end(), 0);
            for (Id j=0; j<g.size(); ++j) if (w[j]) {
                for (Id i=g.start[j]; i<g.start[j+1]; ++i) {
                    Id a = g.edges[i];
                    y[a>>5] += Wide(multiplicity(a & mask))*w[j];
                }
            }
            for (Id i=0; i<g.size(); ++i) {
                check(y[i]<=std::numeric_limits<Nat>::max(), "short count");
                w[i] = Nat(y[i]);
            }
            std::cout << ' ' << w[0];
        }
        if (images) {
            std::cout << ' ' << block.size();
            for (Id q : block) std::cout << ' ' << q;
        }
        std::cout << std::endl;
    }
};

int main(int argc, char** argv) {
    try {
        Certificate job;
        job.images = argc==2 && std::string(argv[1])=="--roots";
        check(argc==1 || job.images, "usage: paired_preimages [--roots]");
        while (std::cin >> job.base) {
            check(bool(std::cin >> job.bits >> job.carries >> job.target), "incomplete job");
            job.validate();
            if (job.images) {
                int width;
                check(bool(std::cin >> width) && 0<width && width<=100000, "outer width");
                job.outer.resize(width);
                for (int& q : job.outer)
                    check(bool(std::cin >> q) && 0<=q && q<=2*job.base-2, "outer sum");
            }
            job.run();
        }
        check(std::cin.eof(), "bad input");
    } catch (const std::exception& error) {
        std::cerr << error.what() << '\n';
        return 1;
    }
}
