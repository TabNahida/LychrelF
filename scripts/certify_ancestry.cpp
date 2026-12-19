// Unambiguous paths labelled by INPUT sums. Multiple arcs with the same
// label are allowed, with disjoint continuation languages on accepted paths.
// g++ -std=c++20 -O3 -Wall -Wextra certify_ancestry.cpp -lgmpxx -lgmp
#include <algorithm>
#include <array>
#include <cstdint>
#include <gmpxx.h>
#include <iostream>
#include <stdexcept>
#include <string>
#include <vector>

using Id = std::uint32_t;
using Key = std::uint64_t;
using std::vector;
using std::string;
constexpr Id none = ~Id(0);
constexpr Id limit = 8000000;

void require(bool ok, const char* message) {
    if (!ok) throw std::runtime_error(message);
}

// A row starts with a mask of possible centers. Bit b means an empty
// gap. Other entries encode an arc with the sum in its bottom four bits.
// Children always precede parents. Share literally identical rows.
struct Graph {
    int b;
    Id root = 0;
    vector<vector<Id>> rows{{0}};
    vector<Id> slots;
    vector<Id> memo;

    explicit Graph(int base): b(base), slots(1024) {}

    size_t bucket(const vector<Id>& row) const {
        Key key = 0;
        for (Id entry : row) key = key*0x9e3779b97f4a7c15ULL + entry;
        size_t k = (key^(key>>32)) & (slots.size()-1);
        while (slots[k] && rows[slots[k]] != row) k = (k+1) & (slots.size()-1);
        return k;
    }

    Id put(vector<Id> row) {
        if (row.size()==1 && !row[0]) return 0;
        std::sort(row.begin()+1, row.end());
        require(std::adjacent_find(row.begin()+1, row.end()) == row.end(), "ambiguous arc");
        if (2*rows.size()>=slots.size()) {
            slots.assign(2*slots.size(), 0);
            for (Id i=1; i<rows.size(); ++i) slots[bucket(rows[i])] = i;
        }
        size_t k = bucket(row);
        if (slots[k]) return slots[k];
        require(rows.size()<limit, "node limit");
        slots[k] = rows.size();
        rows.push_back(std::move(row));
        return slots[k];
    }

    void initial(const string& word) {
        vector<Id> result{0};
        // For a fixed input length, at most one reflected-sum list can
        // produce the literal word. Each high column fixes a two-integer
        // interval. At most one value matches the low residue.
        for (int growth : {0, 1}) {
            int n = int(word.size())-growth;
            if (n<2 || (growth && word[0]!='1')) continue;
            int c=0, h=growth;
            vector<Id> pairs;
            for (int j=0; j<n/2; ++j) {
                int x = word[word.size()-1-j]-'0', y = word[j+growth]-'0';
                int q = x-c;
                if (q < y+b*h-1) q += b;
                c = (q+c)/b;
                h = y+b*h-q;
                if (h<0 || h>1 || q>2*b-2 || q<int(!j)) break;
                pairs.push_back(q);
            }
            if (int(pairs.size())!=n/2) continue;
            int center = b;
            if (n%2) {
                int twice = word[growth+n/2]-'0'+b*h-c;
                if (twice<0 || twice%2 || twice>=2*b) continue;
                center = twice/2;
            } else if (c!=h) continue;
            Id v = put({1u<<center});
            for (int j=n/2-1; j>0; --j) v = put({0, (v<<4)|pairs[j]});
            result.push_back((v<<4)|pairs.front());
        }
        root = put(std::move(result));
        vector<Id>().swap(slots);
    }

    // Prepend one addition. A growing row buffers the high output digit
    // before its adjustment by the as-yet unknown carry. An ordinary
    // row stores just the outgoing high carry.
    Id lift(const Graph& g, Id v, bool growth, int c, int z, bool differs, bool first) {
        Id key = (v*(b+3) + (growth ? z+3 : z))*4 + 2*c + differs;
        // The old root has no incoming arcs. Only there is first true.
        require(first==(v==g.root), "outer marker");
        if (memo[key]!=none) return memo[key];
        const auto& row = g.rows[v];
        vector<Id> result{0};
        if (!first) {
            if (differs) {
                if (!growth && c==z && (row[0]>>b & 1)) result[0] |= 1u<<b;
                if (growth && z+c>=0 && z+c<b && (row[0]>>(z+c) & 1)) result[0] |= 1u<<b;
            }
            for (int d=0; d<b; ++d) {
                int h=(2*d+c)/b, x=(2*d+c)%b;
                if (!growth) {
                    if (differs && h==z && (row[0]>>x & 1)) result[0] |= 1u<<d;
                } else {
                    int y=z+h;
                    if (y<0 || y>=b || (!differs && x==y)) continue;
                    for (size_t j=1; j<row.size(); ++j)
                        if (int(row[j]&15)==x+y && (g.rows[row[j]>>4][0]>>b & 1))
                            result[0] |= 1u<<d;
                }
            }
        }
        for (int q=first; q<=2*b-2; ++q) {
            int C=(q+c)/b, x=(q+c)%b;
            for (int h=growth && first; h<=1; ++h) {
                int y=growth ? z+h : q+h-b*z;
                int Z=growth ? q-b*h : h;
                if (Z < -1 || Z>=b || y<int(first) || y>=b) continue;
                for (size_t j=1; j<row.size(); ++j) if (int(row[j]&15)==x+y) {
                    Id t=lift(g,row[j]>>4,growth,C,Z,differs || x!=y,false);
                    if (t) result.push_back((t<<4)|q);
                }
            }
        }
        return memo[key]=put(std::move(result));
    }

    void previous(const Graph& g) {
        memo.assign(g.rows.size()*(b+3)*4, none);
        Id v = lift(g,g.root,false,0,0,false,true);
        Id w = lift(g,g.root,true,0,0,false,true);
        vector<Id> both = rows[v];
        both.insert(both.end(), rows[w].begin()+1, rows[w].end());
        root = put(std::move(both));
        vector<Id>().swap(slots);
        vector<Id>().swap(memo);
    }

    struct Entry {
        int width;
        mpz_class total, pal;
        string least, least_good;

        void add(const mpz_class& n, const mpz_class& p, const string& x, const string& y) {
            if (total==0 || least>x) least=x;
            if (n>p && (total==pal || least_good>y)) least_good=y;
            total += n;
            pal += p;
        }
    };

    static Entry& find(vector<Entry>& entries, int width) {
        for (auto& r : entries) if (r.width==width) return r;
        entries.push_back({width,0,0,"",""});
        return entries.back();
    }

    bool report(int depth) const {
        vector<Id> uses(rows.size());
        for (const auto& row : rows)
            for (size_t j=1; j<row.size(); ++j) ++uses[row[j]>>4];
        vector<vector<Entry>> count(rows.size());
        for (Id i=1; i<=root; ++i) {
            const auto& row=rows[i];
            if (row[0]>>b & 1) find(count[i],0).add(1,1,"","");
            for (int d=0; d<b; ++d)
                if (row[0]>>d & 1) find(count[i],1).add(1,1,string(1,char('0'+d)),"");
            for (size_t k=1; k<row.size(); ++k) {
                Id v=row[k]>>4;
                int q=row[k]&15;
                int lo=std::max(int(i==root), q-b+1), hi=std::min(q,b-1);
                require(lo<=hi && v<i, "invalid edge");
                char a='0'+lo, z='0'+q-lo;
                for (const auto& tail : count[v]) {
                    string least=a+tail.least+z, good;
                    if (a!=z) good=least;
                    else if (tail.total>tail.pal) good=a+tail.least_good+z;
                    else if (lo<hi) good=char(a+1)+tail.least+char(z-1);
                    mpz_class pal=0;
                    if (q%2==0 && lo<=q/2 && q/2<=hi) pal=tail.pal;
                    mpz_class total=(hi-lo+1)*tail.total;
                    require((total>pal)==!good.empty(), "palindrome subtraction");
                    find(count[i],tail.width+2).add(total,pal,least,good);
                }
                if (!--uses[v]) vector<Entry>().swap(count[v]);
            }
        }
        auto& last=count[root];
        std::sort(last.begin(),last.end(),[](const Entry& x,const Entry& y){return x.width<y.width;});
        bool ok=false;
        for (const auto& r : last) if (r.total>r.pal) {
            std::cout << depth << ' ' << r.width << ' ' << r.total-r.pal
                      << ' ' << r.least_good << '\n';
            ok=true;
        }
        return ok;
    }
};

int main() {
    try {
        int b;
        string word;
        while (std::cin>>b) {
            require(bool(std::cin>>word) && (b==3 || b==6) && word[0]!='0'
                    && std::all_of(word.begin(),word.end(),[&](char d){return d>='0' && d<'0'+b;})
                    && !std::equal(word.begin(),word.end(),word.rbegin()), "bad target");
            std::cout << "START " << b << ' ' << word << '\n';
            std::cout << "0 " << word.size() << " 1 " << word << '\n';
            Graph g(b);
            g.initial(word);
            for (int depth=1; g.root; ++depth) {
                require(depth<=2000, "depth limit");
                if (!g.report(depth)) break;
                Graph prev(b);
                prev.previous(g);
                g=std::move(prev);
            }
            std::cout << "END" << std::endl;
        }
        require(std::cin.eof(), "bad input");
    } catch (const std::exception& e) {
        std::cerr << e.what() << '\n';
        return 1;
    }
}
