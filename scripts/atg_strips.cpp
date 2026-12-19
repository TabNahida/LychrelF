// Exact transfer ranks of neutral strips. See docs/atg-carry-cuts.md.
#include "neutral_tree.hpp"
#include <iostream>
#include <limits>
#include <string>

using namespace strip;
using std::vector;
constexpr Id missing = std::numeric_limits<Id>::max();

void columns(const Tree& t, Id u, Edge edge) {
    Id v = edge.dest;
    Id c=u&t.mask, h=t.mask^c^(u>>t.m);
    Id C=v&t.mask, H=t.mask^C^(v>>t.m);
    int q=edge.sum;
    check(q>=0 && q<=2*t.base-2, "sum range");
    for (int i=0; i<t.m; ++i) {
        int x=q+int(c>>i & 1)-t.base*int(C>>i & 1);
        int y=q+int(H>>i & 1)-t.base*int(h>>i & 1);
        check(x>=0 && y>=0 && x<t.base && y<t.base, "invalid column");
        q=x+y;
    }
    check(q==t.base-1, "nonneutral final sum");
}

vector<int> breadth(const Tree& t, bool reverse) {
    vector<Id> queue{0};
    vector<int> d(t.size,-1);
    d[0]=0;
    for (Id j=0; j<queue.size(); ++j) {
        Id u=queue[j];
        check(d[u]==t.distance(u,reverse), "tree distance");
        t.edges(u,reverse,[&](Edge edge) {
            Id v=edge.dest;
            if (d[v]<0) {
                d[v]=d[u]+1;
                queue.push_back(v);
            }
        });
    }
    check(queue.size()==t.size, "not strongly connected");
    return d;
}

void emit(char kind, Id i, Id j, const Word& word) {
    std::cout << kind << ' ' << i << ' ' << j;
    for (int q : word) std::cout << ' ' << q;
    std::cout << '\n';
}

void internal_blocks(const Tree& t) {
    vector<vector<Id>> step(t.size,vector<Id>(2*t.base-1,missing));
    for (Id i=0; i<t.size; ++i)
        t.edges(i,false,[&](Edge e) {
            check(step[i][e.sum]==missing, "nondeterministic");
            step[i][e.sum]=e.dest;
        });

    // Check the full matrix of every selected interior word. It must
    // have a single unit entry and zero entries at all other sources.
    for (Id i=0; i<t.size; ++i) for (Id j=0; j<t.size; ++j) {
        Word w=t.connect(i,j,4*t.m,true);
        for (Id k=0; k<t.size; ++k) {
            Id v=k;
            for (int q : w) {
                v=step[v][q];
                if (v==missing) break;
            }
            check(v==(k==i ? j : missing), "interior matrix not a unit");
        }
        if (t.m<=2) emit('M',i,j,w);
    }

    // Independent check of failure at the preceding length. Odd
    // projected returns to a deepest mask must visit the root.
    Id e=0;
    for (int j=1; j<=t.m; ++j) e ^= Tree::prefix(j);
    Id deep=e<<t.m;
    vector<unsigned char> active(t.size);
    active[deep]=1;
    for (int r=1; r<=4*t.m+1; ++r) {
        vector<unsigned char> next(t.size);
        for (Id i=0; i<t.size; ++i) if (active[i])
            t.edges(i,false,[&](Edge a){next[a.dest]=1;});
        if (r%2) check(bool(next[deep])==(r==4*t.m+1), "odd return threshold");
        active.swap(next);
    }
}

void audit(int m) {
    check(m<=11, "explicit graph limit");
    Tree t(m);
    auto left=breadth(t,false), right=breadth(t,true);
    vector<vector<Id>> counts(3*m+1,vector<Id>(3*m+1));
    Id edges=0;
    for (Id i=0; i<t.size; ++i) {
        ++counts.at(left[i]).at(right[i]);
        t.edges(i,false,[&](Edge e){
            ++edges;
            columns(t,i,e);
            int lifetime=e.sum==t.base-1 ? 0 : m-std::countr_zero(unsigned(std::abs(e.sum-t.base+1)));
            auto inv=t.move(e.dest,lifetime,true);
            check(inv.sum==e.sum && inv.dest==i, "nonunique inverse");
        });
    }
    check(edges==Id(t.base)*(2*t.base-1), "edge total");
    std::cout<<"B "<<m<<' '<<t.size<<' '<<edges<<'\n';
    for (int a=0; a<=3*m; ++a) for (int b=0; b<=3*m; ++b)
        if (counts[a][b]) std::cout<<"D "<<a<<' '<<b<<' '<<counts[a][b]<<'\n';
    if (m<=3) {
        for (Id i=0; i<t.size; ++i) {
            emit('L',0,i,t.connect(0,i,3*m,false));
            emit('R',i,0,t.connect(i,0,3*m,false));
        }
    }
    if (m<=4) internal_blocks(t);
    std::cout<<"END"<<std::endl;
}

int main(int argc, char** argv) {
    try {
        if (argc==1) {
            for (int m=1; m<=10; ++m) audit(m);
        } else {
            check(argc==6, "usage: atg_strips m source target length internal");
            Tree t(std::stoi(argv[1]));
            Id i=std::stoul(argv[2]), j=std::stoul(argv[3]);
            emit('W',i,j,t.connect(i,j,std::stoi(argv[4]),std::stoi(argv[5])!=0));
        }
    } catch (const std::exception& e) {
        std::cerr<<e.what()<<'\n';
        return 1;
    }
}
