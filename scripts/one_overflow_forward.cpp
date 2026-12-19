// One-overflow column search. An ordinary low carry may differ from
// the exterior high carry only on one contiguous interval of neutral rows.
#include <bit>
#include <cstdint>
#include <iostream>
#include <stdexcept>
#include <string>
#include <unordered_set>
#include <vector>

namespace {
using Key = std::uint64_t;
using Int = std::int64_t;

struct Forward {
    int p, n, b, L, D;
    int low, high, c, z;
    bool first;
    std::unordered_set<Key> seen;
    std::vector<Key> nodes;
    Key edges = 0;

    Key encode(int A, int H, int C, int Z) const {
        return (((Key(Z+1)*2+C)*L+H)*L+A);
    }

    void propose(int A) {
        for (int carry=first; carry<=1; ++carry) {
            int y0=z+carry;
            if (y0<0 || y0>=b) continue;
            for (int C=0; C<=1; ++C) {
                // D*s + H = v, with -1<=s<=b-1 and 0<=H<=D.
                Int v=Int(b)*(A+high+C)-low-Int(L)*(c+y0);
                if (v < -D || v > Int(D)*b) continue;
                Int largest=(v+D)/D-1;
                for (Int s=largest; s>=largest-1; --s) {
                    Int H=v-s*D;
                    if (H<0 || H>D) continue;
                    int x0=int(s)+c;
                    Int qb=s+Int(b)*C, Z=qb-Int(b)*carry;
                    if (x0<0 || x0>=b || Z < -1 || Z>=b || qb<0 || qb>2*n) continue;
                    int q=x0+y0;
                    for (int j=p-2; j>=0; --j) {
                        int x=q+((low>>j)&1)-b*((A>>j)&1);
                        int y=q+((H>>j)&1)-b*((high>>j)&1);
                        if (x<0 || x>=b || y<int(first) || y>=b) {
                            q=-1;
                            break;
                        }
                        q=x+y;
                    }
                    if (q!=qb) continue;
                    ++edges;
                    Key next=encode(A,int(H),C,int(Z));
                    if (seen.insert(next).second) nodes.push_back(next);
                }
            }
        }
    }

    void expand(Key key, bool outer) {
        first=outer;
        if (first) {
            low=high=c=z=0;
        } else {
            low=key&D;
            key/=L;
            high=key&D;
            key/=L;
            c=key&1;
            z=int(key>>1)-1;
        }
        propose(high);
        unsigned diff=low^high;
        for (unsigned v=diff; v; v&=v-1) {
            unsigned j=v&-v, change=0;
            while (diff&j) {
                change|=j;
                propose(high^change);
                j<<=1;
            }
        }
    }

    void run(int base, int period, const std::vector<int> &digits) {
        b=base;
        p=period;
        n=b-1;
        L=1<<(p-1);
        D=L-1;
        if (n<L || 2*p+std::bit_width(unsigned(b))>64)
            throw std::invalid_argument("encoding or endpoint bound");
        nodes.clear();
        seen.clear();
        edges=0;
        if (seen.bucket_count()>10000) seen.rehash(0);
        std::vector<std::pair<Key,int>> targets;
        for (int d:digits) {
            int mask=int(Int(d)*(2*L-1)/n);
            targets.push_back({encode(mask/2,mask/2,mask%2,d-mask%2),0});
        }
        nodes.push_back(0); // distinct exterior root
        std::size_t i=0;
        for (int dep=0; i<nodes.size(); ++dep) {
            std::size_t stop=nodes.size();
            if (stop>10000000) throw std::runtime_error("resource limit, no decision");
            for (; i<stop; ++i) {
                if (i && (nodes[i]&D)==((nodes[i]/L)&D))
                    for (auto &[t,d]:targets) if (t==nodes[i]) d=dep;
                expand(nodes[i],!i);
            }
        }
        std::cout<<b<<' '<<std::string(p-1,'0')<<"1 "<<nodes.size()<<' '<<edges;
        for (auto [t,d]:targets) std::cout<<" "<<d;
        std::cout<<'\n';
    }
};
}

int main() try {
    std::ios::sync_with_stdio(false);
    std::cin.tie(nullptr);
    int b, m;
    std::string bits;
    Forward state;
    while (std::cin>>b>>bits>>m) {
        if (bits.size()<3 || bits.size()>17 || b<4 || b>300000000 ||
            bits!=std::string(bits.size()-1,'0')+"1" || m<1 || m>b-2) return 2;
        std::vector<int> ds(m);
        for (auto &d:ds) if (!(std::cin>>d) || d<1 || d>=b-1) return 2;
        state.run(b,int(bits.size()),ds);
    }
    return 0;
} catch (const std::exception &error) {
    std::cerr<<error.what()<<'\n';
    return 1;
}
