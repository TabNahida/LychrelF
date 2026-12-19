// Independent check by solving each temporal segment BACKWARDS from
// its last pair sum. No forward segment tables or orbit code imported.
#include <algorithm>
#include <array>
#include <bit>
#include <cstdint>
#include <iostream>
#include <memory>
#include <stdexcept>
#include <unordered_map>
#include <vector>
#ifdef _OPENMP
#include <omp.h>
#else
int omp_get_max_threads() { return 1; }
#endif

namespace {
#ifdef WIDE_CUT
using Key = unsigned _BitInt(256);
#else
using Key = __uint128_t;
#endif
using Mask = std::uint64_t;
constexpr int max_g = 31, max_q = 19;
int base, period, growth, offset_bits;
struct Link { int before, output; };
struct Segment {
    unsigned last = 0, image[max_q] = {};
    std::vector<Link> incoming[max_q];
    // Backwards support of the already chosen successor suffix.
    // Build on three small pieces of the output-sum mask.
    unsigned inverse[3][128] = {};
    void index() {
        for (int i=0; i<3; ++i) {
            for (int j=0; j<7; ++j) {
                int t=7*i+j;
                if (t>=max_q) continue;
                for (Link v : incoming[t]) inverse[i][1<<j] |= 1u<<v.before;
            }
            for (int a=1; a<128; ++a)
                inverse[i][a] |= inverse[i][a&(a-1)] | inverse[i][a&(-a)];
        }
    }
    unsigned pull(unsigned set) const {
        return inverse[0][set&127] | inverse[1][(set>>7)&127] | inverse[2][set>>14];
    }
};
std::vector<Segment> segments[6];

// Low-order two bits per nonoverflow, followed by low carry and z+1.
// Given the following sum t, recover the previous sum q by trying both
// unknown bits. Check the low and high digit inequalities independently.
void invert(Segment &seg, int last, int code, int index, int t, int output, bool overflow) {
    if (index < 0) {
        seg.incoming[last].push_back({t, output});
        seg.last |= 1u<<last;
        seg.image[t] |= 1u<<last;
        return;
    }
    int bits = code>>(2*index), c = bits&1;
    for (int C : {0, 1}) for (int a : {0, 1}) {
        int q, y, next;
        if (overflow) {
            y = (bits>>1)-1+a;
            q = t-y-c+base*C;
            int z = q-base*a;
            if (z < -1 || z >= base) continue;
            next = 2*(z+1)+C;
        } else {
            int h = (bits>>1)&1;
            int twice = t-c-a+base*(C+h);
            if (twice%2) continue;
            q = twice/2;
            y = q+a-base*h;
            next = 2*a+C;
        }
        if (q < 0 || q > 2*base-2 || y < 0 || y >= base || t-y < 0 || t-y >= base) continue;
        invert(seg, last, code, index-1, q, output+(next<<(2*index)), false);
    }
}

void prepare(int b) {
    if (b == base) return;
    base = b;
    offset_bits = std::bit_width(unsigned(base))-1;
    for (int n = 1; n <= 5; ++n) {
        segments[n].clear();
        segments[n].resize(1<<(2*n+offset_bits));
        for (int i = 0; i < int(segments[n].size()); ++i)
            for (int r = 0; r <= 2*b-2; ++r)
                invert(segments[n][i], r, i, n-1, r, 0, true);
        for (auto &v:segments[n]) v.index();
    }
}

// Direct outer digits. Use reachability by remaining length and growth
// to prune. Canonicalize by the least cyclic string starting after a one.
struct Roots {
    std::unordered_map<Mask, std::vector<Key>> groups;
    int possible[63][32][20];
    int start;

    bool can(int n, int g, int q) {
        if (!n) return !g && q == start;
        int &v = possible[n][g][q];
        if (v != -1) return v;
        bool ok = g && q+1 >= base && can(n-1, g-1, 1+q%base);
        for (int y : {q, q+1})
            if (n>1 && y<base && can(n-1, g, q+y)) ok = true;
        v = ok;
        return ok;
    }
    void extend(int i, int g, int x, int y, Mask schedule, Key code, int shift) {
        if (i == period) {
            if (x+1 != start || y != 1 || g) return;
            // First temporal bit is least significant. Use the minimum
            // numeric rotation among those with last bit one.
            Mask v = schedule;
            for (int j = 1; j < period; ++j) {
                v = (v>>1)|((v&1)<<(period-1));
                if ((v>>(period-1)) && v<schedule) return;
            }
            groups[schedule].push_back(code);
            return;
        }
        int q = x+y;
        if (!can(period-i, g, q)) return;
        int low = q%base, carry = q/base;
        if (g && q+1 >= base) {
            int value = 2*(q-base+1)+carry;
            extend(i+1, g-1, low, 1, schedule|(Mask(1)<<i),
                   code|(Key(value)<<shift), shift+2+offset_bits);
        }
        if (i+1<period)
            for (int H : {0,1}) if (q+H<base)
                extend(i+1, g, low, q+H, schedule,
                       code|(Key(2*H+carry)<<shift), shift+2);
    }
    void find() {
        for (start=1; start<=base; ++start) {
            for (auto &by_growth : possible)
                for (auto &by_sum : by_growth) std::fill_n(by_sum, 20, -1);
            extend(0, growth, start-1, 1, 0, 0, 0);
        }
    }
};

struct Schedule {
    int length[max_g], pos[max_g], width, turn;
    std::vector<Key> bulk;
    explicit Schedule(Mask m) {
        int n=0, j=0;
        width=turn=0;
        for (int i=0; i<period; ++i) {
            ++n;
            if ((m>>i)&1) {
                if (n>5) throw std::logic_error("long run");
                length[j]=n;
                pos[j++]=width;
                width+=2*n+offset_bits;
                n=0;
            }
        }
        for (int i=1; i<period; ++i)
            if (((m>>i)|((m&((Mask(1)<<i)-1))<<(period-i)))==m) {
                turn=2*i+offset_bits*std::popcount(m&((Mask(1)<<i)-1));
                break;
            }
        for (int d=1; d<base-1; ++d) {
            int x=d, s=0;
            Key v=0;
            for (int i=0; i<period; ++i) {
                int c=(2*x>=base), bit=(m>>i)&1;
                x=(2*x)%(base-1);
                v+=Key(c+2*(bit ? x-c+1 : c))<<s;
                s+=2+bit*offset_bits;
            }
            if (x==d) bulk.push_back(v); // includes all time alignments
        }
    }
    Key normalize(Key w) const {
        if (!turn) return w;
        Key answer=w, mask=(Key(1)<<turn)-1;
        for (int i=turn; i<width; i+=turn) {
            w=(w>>turn)|((w&mask)<<(width-turn));
            answer=std::max(answer,w);
        }
        return answer;
    }
};

struct Cursor {
    const Segment *block[max_g];
    unsigned prefix[max_g+1];
    std::vector<Key> next;
    void walk(int j, int t, Key key, const Schedule &s, unsigned after) {
        if (j<0) { next.push_back(s.normalize(key)); return; }
        for (Link l : block[j]->incoming[t]) {
            if (!((prefix[j]>>l.before)&1)) continue;
            unsigned before = segments[s.length[j]][l.output].pull(after);
            if (before) walk(j-1,l.before,key|(Key(l.output)<<s.pos[j]),s,before);
        }
    }
    void expand(Key key, const Schedule &s) {
        for (int j=0; j<growth; ++j) {
            auto &list=segments[s.length[j]];
            block[j]=&list[(key>>s.pos[j])&(list.size()-1)];
        }
        for (unsigned m=block[growth-1]->last; m; m &= m-1) {
            int a=std::countr_zero(m);
            unsigned r=prefix[0]=1u<<a;
            for (int i=0; i<growth && r; ++i) {
                unsigned t=0;
                while (r) {
                    t |= block[i]->image[std::countr_zero(r)];
                    r &= r-1;
                }
                r=prefix[i+1]=t;
            }
            if ((r>>a)&1) walk(growth-1,a,0,s,(1u<<(2*base-1))-1);
        }
    }
};

// A bounded direct-mapped cache. Equality is always on the full key.
// Clearing or evicting keys can only repeat work.
struct Cache {
    std::vector<Key> slots;
    bool zero = false;
    bool skip(Key key) {
        if (!key) { bool previous=zero; zero=true; return previous; }
        if (slots.empty()) slots.resize(4096);
        Mask h=Mask(key^(key>>51))*0xbf58476d1ce4e5b9ULL;
        h=(h^(h>>32))*0x94d049bb133111ebULL;
        Key &slot=slots[(h>>24)&(slots.size()-1)];
        if (slot==key) return true;
        slot=key;
        return false;
    }
};

Mask check(Mask m, std::vector<Key> &q) {
    Schedule s(m);
    for (Key &v:q) v=s.normalize(v);
    Mask steps=0;
    Cache cache;
    std::vector<Cursor> workers(omp_get_max_threads());
    while (!q.empty()) {
        steps+=q.size();
        if (steps/100000000 != (steps-q.size())/100000000)
            std::cerr<<base<<" "<<period<<" "<<growth<<" "<<steps<<" "<<q.size()<<std::endl;
        if (q.size()>20000000) throw std::runtime_error("audit cap");
        if (steps>20000 && cache.slots.size()<65536) cache.slots.resize(65536);
        if (steps>2000000 && cache.slots.size()<(1u<<24)) cache.slots.resize(1u<<24);
        size_t live=0;
        for (Key key:q) {
            if (cache.skip(key)) continue;
            for (Key t:s.bulk) if (t==key) throw std::runtime_error("bulk");
            q[live++]=key;
        }
        int jobs=live>2000 ? int(workers.size()) : 1;
        #pragma omp parallel for if(jobs>1)
        for (int j=0; j<jobs; ++j)
            for (size_t k=live*j/jobs; k<live*(j+1)/jobs; ++k)
                workers[j].expand(q[k],s);
        q.clear();
        for (auto &w:workers) {
            q.insert(q.end(),w.next.begin(),w.next.end());
            w.next.clear();
        }
    }
    return steps;
}
}

int main() {
    int b;
    while (std::cin>>b>>period>>growth) {
        if ((b!=6 && b!=10) || period<2 || period>62 || growth<=0 || growth>31 ||
            2*period+(b==6?2:3)*growth>int(sizeof(Key)*8)) return 2;
        prepare(b);
        auto roots=std::make_unique<Roots>();
        roots->find();
        Mask calls=0;
        for (auto &[m,first]:roots->groups) calls+=check(m,first);
        std::cout<<b<<" "<<period<<" "<<growth<<" "<<roots->groups.size()
                 <<" "<<calls<<std::endl;
    }
    return 0;
}
