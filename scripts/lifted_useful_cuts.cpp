// Find every cut lying on a successful path for a known positive case.
// Each search first exhausts one direction. In the other direction
// only the cuts belonging to the complete side still need expanding.
#define main unused_lifted_driver
#include "lifted_one_overflow.cpp"
#undef main
#define main unused_raw_driver
#include "audit_lifted_one_overflow.cpp"
#undef main

namespace {
struct Useful {
    int p, j;
    Int k, d, n;
    std::vector<Id> result;
    void lifted() {
        Search s(p);
        s.k=k;
        s.n=n;
        s.b=n+1;
        s.hit=false;
        auto &a=s.left, &v=s.right;
        a.init(exterior);
        Int A=(s.L*d-2*s.B*(j/2))/(s.B*s.B);
        v.init({A,j/2,j%2});
        while (a.head<a.keys.size() || v.head<v.keys.size()) {
            bool l=a.head==a.keys.size(), r=v.head==v.keys.size();
            if (r || (!l && a.head<=v.head)) {
                if (r && !v.position.contains(a.keys[a.head])) ++a.head;
                else s.forward();
            } else {
                auto x=v.keys[v.head];
                if (x==exterior || (l && !a.position.contains(x))) ++v.head;
                else s.reverse();
            }
            if (a.head+v.head>16000000) throw std::runtime_error("incomplete lift");
        }
        for (auto x:a.keys) if (v.position.contains(x)) {
            int t=(x.A-x.h)&s.D;
            Entry y{s.extent(x)-x.c,x.c,t,x.h};
            result.push_back(y.code());
        }
        std::cout<<a.head<<" "<<v.head;
    }

    void raw() {
        Audit s;
        s.b=n+1;
        s.scale=1<<(p-1);
        s.denominator=2*s.scale-1;
        auto &a=s.in,&v=s.out;
        Entry root{0,0,0,0};
        a.start(root);
        int bits=0;
        Int u=d;
        for (int i=0;i<p-1;++i) {
            bits=2*bits+(2*u>=s.b);
            u=(2*u)%n;
        }
        int c=2*u>=s.b;
        v.start({d-c,c,bits,bits});
        while (a.head<a.data.size() || v.head<v.data.size()) {
            size_t l=a.data.size()-a.head,r=v.data.size()-v.head;
            if (!r || (l && l<r)) {
                Entry x=a.data[a.head++];
                if (r || v.seen.contains(x.code())) s.from_ends(x,x.code()==root.code());
            } else {
                Entry x=v.data[v.head++];
                if (x.code()!=root.code() && (l || a.seen.contains(x.code()))) s.from_center(x);
            }
            if (a.head+v.head>16000000) throw std::runtime_error("incomplete audit");
        }
        for (auto x:v.seen) if (a.seen.contains(x)) result.push_back(x);
        std::cout<<a.head<<" "<<v.head;
    }

    void run(bool audit) {
        Int B=(1LL<<p)-1;
        if (k<1 || k>25000000 || j<1 || j>=B || (k*j-4*(j/2))%B)
            throw std::invalid_argument("target");
        n=k*B*B;
        d=k*B*j;
        std::cout<<p<<" "<<k<<" "<<j<<" ";
        if (audit) raw();
        else lifted();
        std::sort(result.begin(),result.end());
        std::cout<<" "<<result.size();
        for (auto t:result) std::cout<<" "<<t;
        std::cout<<std::endl;
    }
};
}

int main(int argc,char **argv) try {
    if (argc!=2 || (std::string(argv[1])!="lift" && std::string(argv[1])!="audit")) return 2;
    int p,j;
    Int k;
    while (std::cin>>p>>k>>j) {
        if (p!=3 && p!=5 && p!=7) return 2;
        Useful u{p,j,k,0,0,{}};
        u.run(std::string(argv[1])=="audit");
    }
    return 0;
} catch (const std::exception &e) {
    std::cerr<<e.what()<<std::endl;
    return 1;
}
