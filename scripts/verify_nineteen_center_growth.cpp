// Independent retained-width integer arithmetic for every declared growth input.
#include <algorithm>
#include <cstdint>
#include <iostream>
#include <utility>
#include <vector>
using Integer = std::uint64_t;
Integer powers[15];
Integer reverse(Integer value, int width) {
    Integer result = 0;
    for (int i=0; i<width; ++i) {
        result = 19*result+value%19;
        value /= 19;
    }
    return result;
}
int digit(Integer value, int position) { return (value/powers[position])%19; }
int main() {
    powers[0]=1;
    for (int i=1; i<15; ++i) powers[i]=19*powers[i-1];
    for (int width=0; width<=8; ++width) {
        int count=1;
        for (int i=0; i<width/2; ++i) count*=37;
        if (width%2) count*=19;
        int survived=0;
        std::vector<std::pair<int,int>> edges;
        for (int code=0; code<count; ++code) {
            int remaining=code;
            Integer value=0;
            for (int i=0; i<width/2; ++i) {
                const int sum=remaining%37;
                remaining/=37;
                const int low=std::min(sum,18);
                value+=low*powers[i]+(sum-low)*powers[width-1-i];
            }
            if (width%2) value+=remaining*powers[width/2];
            int n=width;
            bool defined=true;
            for (int step=0; step<6; ++step) {
                const Integer first=value+reverse(value,n);
                if (first>=powers[n]) { defined=false; break; }
                value=first+reverse(first,n)+1;
                ++n;
            }
            if (!defined) continue;
            ++survived;
            if (digit(value,0)+digit(value,n-1)!=16 ||
                digit(value,1)+digit(value,n-2)!=23 ||
                digit(value,2)+digit(value,n-3)!=9) continue;
            int target=0, place=1;
            for (int i=0; i<width/2; ++i) {
                target+=place*(digit(value,3+i)+digit(value,n-4-i));
                place*=37;
            }
            if (width%2) target+=place*digit(value,3+width/2);
            edges.emplace_back(code,target);
        }
        std::cout<<"{\"width\":"<<width<<",\"count\":"<<count
                 <<",\"survive6\":"<<survived<<",\"edge_pairs\":[";
        for (std::size_t i=0; i<edges.size(); ++i) {
            if (i) std::cout<<',';
            std::cout<<'['<<edges[i].first<<','<<edges[i].second<<']';
        }
        std::cout<<"]}\n";
    }
}
