// Compare the two exact one-layer recursions after decoding their keys.
#define main primary_unused_main
#include "../scripts/period_seven_layers.cpp"
#undef main
#define main audit_unused_main
#include "../scripts/audit_period_seven.cpp"
#undef main
#include <random>

Code inward(const Forward &f,const Audit &a,Word x) {
    Code y=0;
    for (int i=0;i<7;++i) {
        Word t=(x>>f.shift[i])&f.mask[i];
        y|=((t&1)<<i)|((t>>1)<<(a.rank[i]?a.rank[i]:7+i));
    }
    return y;
}

Code outward(const Reverse &r,const Audit &a,Word x) {
    Code y=0;
    for (int i=0;i<r.g;i++) {
        int j=a.last[i], first=j-r.span[i];
        Word t=x>>r.shift[i];
        for (int k=first;k<=j;++k) {
            y|=((t&1)<<k)|(((t>>1)&1)<<(k+7));
            t>>=2;
        }
        y|=(t&((Word(1)<<(r.width-2))-1))<<a.rank[j];
    }
    return y;
}

int main() {
    long long ni=0,no=0,ci=0,co=0;
    std::mt19937 random(4321);
    for (std::string w: {"0000101","0001001","0010101"}) {
        Audit a(w);
        Forward f;
        Reverse r;
        for (int k: {1,2,17,97,127,409,6805,41709,331599}) {
            a.prepare(k);
            f.init(a.b,w);
            a.front.reset();
            a.inward(0,true);
            auto check=[&](const auto &queue,const auto &seen,auto transform) {
                if (queue.data.size()!=seen.values.size()) throw std::logic_error("cardinality");
                for (Word x:queue.data)
                    if (!seen.member(transform(x))) throw std::logic_error("element");
            };
            check(f.q,a.front,[&](Word x){return inward(f,a,x);});
            for (size_t i=0;i<f.q.data.size() && i<2000;++i) {
                Word s=f.q.data[i];
                a.front.reset();
                a.inward(inward(f,a,s),false);
                Forward step;
                step.init(a.b,w);
                step.q.clear();
                step.q.push(s);
                step.expand();
                size_t count=0;
                for (Word x:step.q.data) if (x!=s) {
                    if (!a.front.member(inward(f,a,x))) return 2;
                    ++count;
                }
                if (a.front.values.size()!=count+a.front.member(inward(f,a,s))) return 3;
                ci+=a.front.values.size();
                ++ni;
                f.expand();
            }
            r.init(a.b,w);
            a.start_reverse();
            check(r.q,a.back,[&](Word x){return outward(r,a,x);});
            Reverse test;
            test.init(a.b,w);
            for (size_t i=0;i<r.q.data.size() && i<2000;++i) {
                Word s=r.q.data[i];
                test.q.clear();
                test.q.push(s);
                test.expand();
                a.back.reset();
                a.outward(outward(r,a,s));
                size_t count=0;
                for (Word x:test.q.data) if (x!=s) {
                    if (!a.back.member(outward(r,a,x))) return 4;
                    ++count;
                }
                if (a.back.values.size()!=count+a.back.member(outward(r,a,s))) return 5;
                co+=a.back.values.size();
                ++no;
                r.expand();
            }
        }
        // Exercise nonstable cuts, including the extreme offsets, in
        // bases small enough for many neutral columns to occur.
        for (N b: {4,6,10,16}) {
            a.b=b;
            a.n=b-1;
            f.init(b,w);
            for (int rep=0;rep<10000;++rep) {
                Word key=0;
                for (int i=0;i<7;++i) {
                    unsigned num=w[i]=='1' ? 2*(b+1) : 4;
                    key|=Word(random()%num)<<f.shift[i];
                }
                f.q.clear();
                f.q.push(key);
                f.expand();
                a.front.reset();
                a.inward(inward(f,a,key),false);
                size_t count=0;
                for (Word x:f.q.data) if (x!=key) {
                    if (!a.front.member(inward(f,a,x))) return 6;
                    ++count;
                }
                if (a.front.values.size()!=count+a.front.member(inward(f,a,key))) return 7;
                ci+=a.front.values.size();
                ++ni;
            }
        }
    }
    std::cout<<ni<<" inward cuts, "<<ci<<" outputs, "<<no<<" outward cuts, "<<co<<" outputs\n";
}
