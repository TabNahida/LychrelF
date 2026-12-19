// Independent reverse-tree computation by guessing OUTPUT pairs.
// g++ -std=c++20 -O3 -Wall -Wextra audit_ancestry.cpp -lgmpxx -lgmp
#include <algorithm>
#include <array>
#include <cstdint>
#include <gmpxx.h>
#include <iostream>
#include <map>
#include <stdexcept>
#include <string>
#include <unordered_map>
#include <vector>

using Id = std::uint32_t;
using Key = std::uint64_t;
using std::string;
using std::vector;

template<int B>
struct Language {
    // Label 0..2B-2 is a reflected sum. Field 2B-1 is a mask of
    // terminal centers, with bit B for the even gap.
    static constexpr int gap = 2*B-1;
    static constexpr Id even = 1u << B;
    using Row = std::array<Id, 2*B>;
    struct Hash {
        size_t operator()(const Row& r) const {
            Key h = 0;
            for (Id a : r) h = h*0x9e3779b97f4a7c15ULL+a;
            return h^(h>>31);
        }
    };
    Id root = 0;
    vector<Row> nodes{Row{}};
    vector<int> exact_high;
    std::unordered_map<Row, Id, Hash> ids;
    std::unordered_map<Key, Id> unions, memo;
    static constexpr Id limit = 10000000;

    Id make(const Row& r) {
        if (r == Row{}) return 0;
        auto [it, fresh] = ids.try_emplace(r, nodes.size());
        if (fresh) {
            if (nodes.size() >= limit) throw std::runtime_error("node limit");
            nodes.push_back(r);
        }
        return it->second;
    }

    void singleton(const string& word) {
        int n = word.size();
        Row last{};
        last[gap] = n%2 ? 1u << (word[n/2]-'0') : even;
        root = make(last);
        exact_high.assign(n/2+2, 0);
        for (int i=n/2-1; i>=0; --i) {
            Row next{};
            int y = word[i]-'0', x = word[n-1-i]-'0';
            next[x+y] = root;
            root = make(next);
            exact_high[root] = y;
        }
    }

    Id merge(Id i, Id j) {
        if (j<i) std::swap(i,j);
        if (i==j || !i) return j;
        Key k = (Key(j)<<32) | i;
        if (auto it=unions.find(k); it!=unions.end()) return it->second;
        Row r{};
        for (int q=0; q<gap; ++q) r[q] = merge(nodes[i][q], nodes[j][q]);
        r[gap] = nodes[i][gap] | nodes[j][gap];
        return unions[k] = make(r);
    }

    template<class F> void pairs(Id v, F visit) const {
        for (int r=0; r<gap; ++r) if (nodes[v][r]) {
            int lo = std::max(0,r-B+1), hi = std::min(B-1,r);
            if (!exact_high.empty()) lo = hi = exact_high[v];
            for (int y=lo; y<=hi; ++y) visit(y,r-y,nodes[v][r]);
        }
    }

    // Solve the two columns of a known output for one input sum.
    // c is the incoming low carry, h is the outgoing high carry.
    template<class F> void invert(int c, int h, int x, int y, bool first, F emit) {
        for (int C : {0,1}) {
            int q = x+B*C-c;
            int H = y+B*h-q;
            if (q>=int(first) && q<gap && (H==0 || H==1)) emit(q,C,H);
        }
    }

    // If there was growth, x is the low digit saved from the
    // previous output pair. The high side is never buffered here.
    Id solve(const Language& out, Id v, int c, int h, int x, bool differs, bool first) {
        Key k = (((Key(v)*(B+1)+x+1)*2+c)*2+h)*4 + 2*differs + first;
        if (auto it=memo.find(k); it!=memo.end()) return it->second;
        Row r{};
        Id mask = out.nodes[v][gap];
        if (!first && differs) {
            if (x<0 && c==h && (mask & even)) r[gap] |= even;
            for (int d=0; d<B; ++d) {
                int z = 2*d+c-B*h;
                if (z<0 || z>=B) continue;
                if (x<0 ? (mask>>z & 1) : ((mask & even) && x==z)) r[gap] |= 1u<<d;
            }
        }
        if (x>=0 && differs) {
            // Last pair of an even input. Its high column
            // produces the center digit of the longer output.
            for (int y=0; y<B; ++y) if (mask>>y & 1) {
                invert(c,h,x,y,first,[&](int q, int C, int H) {
                    if (C==H) {
                        Row leaf{};
                        leaf[gap] = even;
                        r[q] = merge(r[q], make(leaf));
                    }
                });
            }
        }
        out.pairs(v, [&](int y, int low, Id child) {
            if (first && x<0 && !y) return;
            invert(c,h,x<0 ? low : x,y,first,[&](int q, int C, int H) {
                Id t = solve(out, child, C, H, x<0 ? -1 : low, differs || y!=low, false);
                r[q] = merge(r[q], t);
            });
        });
        return memo[k] = make(r);
    }

    void previous(const Language& out) {
        root = solve(out, out.root, 0, 0, -1, false, true);
        out.pairs(out.root, [&](int y, int low, Id child) {
            if (y==1) root = merge(root, solve(out, child, 0, 1, low, low!=1, true));
        });
        decltype(ids)().swap(ids);
        decltype(memo)().swap(memo);
        decltype(unions)().swap(unions);
    }

    struct Tally {
        mpz_class count{0};
        string least;
        void add(const mpz_class& n, const string& word) {
            if (n>0) {
                if (count==0 || word<least) least=word;
                count += n;
            }
        }
    };
    using Counts = std::map<int, std::array<Tally,2>>;
    using Cache = std::unordered_map<Id, Counts>;

    // Enumerate the high digit of every split. The two flags mean
    // unrestricted and at least one mismatch, respectively.
    const Counts& tally(Id u, Cache& cache) const {
        auto [it, fresh] = cache.try_emplace(u);
        Counts& t = it->second;
        if (!fresh) return t;
        Id final = nodes[u][gap];
        if (final & even) t[0][0].add(1, "");
        for (int d=0; d<B; ++d) if (final>>d & 1)
            t[1][0].add(1, string(1, char('0'+d)));
        pairs(u, [&](int y, int x, Id v) {
            if (u==root && !y) return;
            for (const auto& [n, entry] : tally(v,cache)) {
                for (int good=0; good<2; ++good) {
                    const auto& a = entry[good && x==y];
                    if (a.count>0)
                        t[n+2][good].add(a.count, char('0'+y)+a.least+char('0'+x));
                }
            }
        });
        return t;
    }

    static void audit(const string& word) {
        Language cur;
        cur.singleton(word);
        std::cout << "START " << B << ' ' << word << '\n';
        for (int i=0; cur.root; ++i) {
            if (i>2000) throw std::runtime_error("depth limit");
            bool nonempty = false;
            {
                Cache cache;
                for (const auto& [n,row] : cur.tally(cur.root, cache)) if (row[1].count>0) {
                    nonempty = true;
                    std::cout << i << ' ' << n << ' ' << row[1].count
                              << ' ' << row[1].least << '\n';
                }
            }
            if (!nonempty) break;
            Language prev;
            prev.previous(cur);
            cur = std::move(prev);
        }
        std::cout << "END" << std::endl;
    }
};

int main() {
    try {
        int b;
        string word;
        while (std::cin>>b) {
            if (!(std::cin>>word) || (b!=3 && b!=6) || word[0]=='0'
                || std::any_of(word.begin(),word.end(),[&](char d){return d<'0'||d>='0'+b;}))
                throw std::runtime_error("expected a positive base-three or base-six word");
            if (b==3) Language<3>::audit(word);
            else Language<6>::audit(word);
        }
        if (!std::cin.eof()) throw std::runtime_error("invalid input");
    } catch (const std::exception& e) {
        std::cerr << e.what() << '\n';
        return 1;
    }
}
