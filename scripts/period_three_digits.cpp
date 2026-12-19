// Independent period-three census. Keep all six carry bits and the
// actual high digit. Guess no low carries. A congruence gives at most
// three possible low digits, checked with literal additions.
#include <array>
#include <cstdint>
#include <iostream>
#include <string>
#include <unordered_map>
#include <vector>

namespace {
using Key = std::uint64_t;
struct Entry { Key key; int distance; };
void census(int b) {
    std::unordered_map<Key,int> distance;
    // Bits 0..2 are exterior low carries, 3..5 exterior high carries.
    // Higher bits are the buffered leading digit in phase zero.
    std::vector<Entry> queue{{(1u<<6)|(1u<<5),0}};
    Key edges=0;
    for (std::size_t i=0; i<queue.size(); ++i) {
        auto [s,depth]=queue[i];
        int y=s>>6;
        for (int a=0; a<4; ++a) {
            // x_0 returns modulo b to 4(x_0+y)+2(c_0+H_0)+c_1+H_1+c_2.
            int offset=4*y+2*((s&1)+(a&1))+((s>>1)&1)+(a>>1)+((s>>2)&1);
            int residue=(b-offset%b)%b;
            for (int v=residue; v<3*b; v+=b) {
                if (v%3) continue;
                int x0=v/3;
                for (int top=0; top<=1; ++top) {
                    int H=a+4*top;
                    int x=x0, high=y, C=0, h=0;
                    for (int t=0; t<3; ++t) {
                        int q=x+high;
                        int low_sum=q+((s>>t)&1), high_sum=q+((H>>t)&1);
                        x=low_sum%b;
                        high=high_sum%b;
                        C|=(low_sum/b)<<t;
                        h|=(high_sum/b)<<t;
                        if (!i && t<2 && !high) { h=8; break; }
                    }
                    if (h!=int((s>>3)&7) || x!=x0) continue;
                    ++edges;
                    Key key=(Key(high)<<6)|(H<<3)|C;
                    if (distance.emplace(key,depth+1).second) queue.push_back({key,depth+1});
                }
            }
        }
    }
    std::cout<<b<<' '<<queue.size()<<' '<<edges;
    for (int j=1; j<=6; ++j) {
        int d=(b-1)/7*j;
        Key target=Key(d)<<6;
        for (int i=0; i<3; ++i) {
            int carry=2*d/b;
            target|=(carry<<i)|(carry<<(i+3));
            d=2*d-b*carry+carry;
        }
        auto pos=distance.find(target);
        std::cout<<' '<<(pos==distance.end() ? 0 : pos->second);
    }
    std::cout<<'\n';
}
}
int main(int argc, char **argv) {
    std::ios::sync_with_stdio(false);
    if (argc!=3) return 2;
    int lo=std::stoi(argv[1]), hi=std::stoi(argv[2]);
    if (lo<1 || hi<lo || hi>1146554) return 2;
    for (int k=lo; k<=hi; ++k) census(49*k+1);
}
