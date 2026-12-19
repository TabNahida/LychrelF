// Exhaust the deferred-carry graph at p=3, overflow 001, b=49k+1.
// Input arguments give an inclusive range of k. The output for each
// base is b, vertex count, labelled edge count and six first distances
// ordered by the initial middle digit j(b-1)/7. Zero means unreachable.
#include <array>
#include <cstdint>
#include <iostream>
#include <stdexcept>
#include <unordered_set>
#include <vector>

namespace {
using Key = std::uint32_t;
struct State {
    int c0, h0, c1, h1, c2, z;
    Key key() const {
        return (Key(z+1)<<5) | (c2<<4) | (h1<<3) | (c1<<2) | (h0<<1) | c0;
    }
};

struct Graph {
    std::unordered_set<Key> seen;
    std::vector<State> nodes;
    std::uint64_t edges = 0;

    void expand(int b, State s, bool first) {
        // q1=2q0+u, q2=2q1+v, q0=q2+w. The cyclic equality
        // determines q0 once all carries are known.
        for (int H=0; H<=1; ++H) for (int A=0; A<=1; ++A) {
            int u=s.c0+H-b*(A+s.h0);
            for (int I=0; I<=1; ++I) for (int B=0; B<=1; ++B) {
                int v=s.c1+I-b*(B+s.h1);
                for (int h=first; h<=1; ++h) for (int C=0; C<=1; ++C) {
                    int y0=s.z+h;
                    if (y0<0 || y0>=b) continue;
                    int w=s.c2+y0-b*C;
                    int num=-2*u-v-w;
                    if (num%3) continue;
                    int q=num/3, r=2*q+u, t=2*r+v;
                    int x1=q+s.c0-b*A, x2=r+s.c1-b*B, x0=t+s.c2-b*C;
                    int y1=q+H-b*s.h0, y2=r+I-b*s.h1;
                    if (x1<0 || x1>=b || x2<0 || x2>=b || x0<0 || x0>=b ||
                        y1<int(first) || y1>=b || y2<int(first) || y2>=b) continue;
                    int z=t-b*h;
                    if (z < -1 || z>=b) continue;
                    ++edges;
                    State next{A,H,B,I,C,z};
                    if (seen.insert(next.key()).second) nodes.push_back(next);
                }
            }
        }
    }

    void search(int b) {
        nodes.push_back({0,0,0,0,0,0}); // distinct first-layer root
        int distance[6]={};
        std::size_t start=0;
        for (int depth=0; start<nodes.size(); ++depth) {
            std::size_t end=nodes.size();
            for (std::size_t i=start; i<end; ++i) {
                State s=nodes[i];
                if (i && s.c0==s.h0 && s.c1==s.h1) {
                    int d=s.z+s.c2;
                    if (d>0 && d<b-1 && d%((b-1)/7)==0) {
                        int j=d/((b-1)/7);
                        if (s.c0==j/4 && s.c1==(j/2)%2 && s.c2==j%2)
                            distance[j-1]=depth;
                    }
                }
                expand(b,s,!i);
            }
            start=end;
        }
        std::cout<<b<<' '<<nodes.size()<<' '<<edges;
        for (int d:distance) std::cout<<' '<<d;
        std::cout<<'\n';
    }
};
}

int main(int argc, char **argv) {
    std::ios::sync_with_stdio(false);
    if (argc!=3) return 2;
    int low=std::stoi(argv[1]), high=std::stoi(argv[2]);
    if (low<1 || high<low || high>1146554) return 2;
    for (int k=low; k<=high; ++k) Graph().search(49*k+1);
}
