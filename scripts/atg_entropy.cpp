// Independent coordinates, numerical Perron diagnostics and exact
// regular block sizes for the approximation of the full strip table.
#include "neutral_tree.hpp"
#include <cmath>
#include <gmpxx.h>
#include <iostream>
#include <numeric>

namespace {
using namespace strip;
using std::vector;
using Real = vector<double>;
using Matrix = vector<vector<mpz_class>>;

double square(double a) {return a*a;}
double entropy(double p) {return p>0 ? -p*std::log2(p) : 0;}
long long micro(double a) {return std::llround(a*1000000);}
double norm2(const Real& v) {
    long double n=0;
    for (double x : v) n+=square(x);
    return double(n);
}

struct Data {
    Tree t;
    vector<Id> offsets{0};
    vector<Edge> arcs;
    Real rho{1};

    // Coordinates are prefix coefficients of (E, c xor f(E)).
    Id encode(Id raw) const {
        Id a=raw>>t.m, c=(raw&t.mask)^Tree::up(a);
        return ((a^(a>>1))<<t.m) | (c^(c>>1));
    }
    Id flip(Id v) const {return v^(v>>t.m);}

    explicit Data(int m): t(m) {
        for (int j=1; j<=m; ++j) {
            double r=rho.back();
            rho.push_back((r+std::sqrt(r*r+4))/2);
        }
        vector<Id> raw(t.size,t.size);
        for (Id v=0; v<t.size; ++v) {
            Id k=encode(v);
            check(raw[k]==t.size,"nonunique encoding");
            raw[k]=v;
        }
        for (Id v=0; v<t.size; ++v) {
            int k=std::bit_width(v>>m);
            for (int j=k; j<=m; ++j) {
                Id bit=j ? Id(1)<<(j-1) : 0;
                Edge a=t.move(raw[v],j);
                a.dest=encode(a.dest);
                check(a.dest==(v^(bit<<m)^(j==k ? bit : 0)),"push/pop");
                Edge rev=t.move(raw[flip(a.dest)],j);
                check(encode(rev.dest)==flip(v) && rev.weight==a.weight,"reflected weight");
                arcs.push_back(a);
            }
            offsets.push_back(arcs.size());
        }
    }

    template<bool digits> void apply(const Real& x, Real& y) const {
        for (Id i=0; i<t.size; ++i) {
            double value=0;
            for (Id j=offsets[i]; j<offsets[i+1]; ++j)
                value+=x[arcs[j].dest]*(digits ? arcs[j].weight : 1);
            y[i]=value;
        }
    }

    // Check the identities for an arbitrary unit vector as well as
    // for square roots of the approximate stationary probabilities.
    double energy(const Real& v) const {
        Real d(t.m+1);
        for (Id i=0; i<t.size; ++i) {
            int j=std::bit_width(i>>t.m);
            if (!j) continue;
            Id bit=Id(1)<<(j-1);
            Id parent=i^(bit<<t.m);
            d[j]+=(square(v[parent]-rho[j]*v[i])+square(v[parent^bit]-rho[j]*v[i]))
                  /(2*rho[j]);
        }
        Real next(t.size);
        apply<false>(v,next);
        long double ray=0;
        for (Id i=0; i<t.size; ++i) ray+=v[i]*next[i];
        double D=std::accumulate(d.begin(),d.end(),0.0);
        check(std::abs(rho.back()-ray-D)<1.e-9,"energy expansion");
        long double total=0;
        auto extension=[&](int cut) {
            Real out(t.size);
            for (Id i=0; i<t.size; ++i) {
                int j=std::bit_width(i>>t.m);
                out[i]=j<=cut ? v[i] : out[i^(Id(1)<<(j-1+t.m))]/rho[j];
            }
            return out;
        };
        Real g=extension(1);
        for (int low=1; low<t.m; low*=2) {
            int top=std::min(t.m,low*2);
            Real h=extension(top);
            long double diff=0;
            for (Id i=0; i<t.size; ++i) {
                total+=low*square(v[i]-g[i]);
                diff+=low*square(h[i]-g[i]);
            }
            double band=std::accumulate(d.begin()+low+1,d.begin()+top+1,0.0);
            check(diff<=2*rho.back()*band+1.e-9,"band energy");
            g.swap(h);
        }
        check(total<=2*rho.back()*D/square(1-1/std::sqrt(2.0))+1.e-9,"dyadic control");
        return D;
    }

    template<bool digits> void stats() const {
        Real x(t.size,1), y(t.size);
        double upper=0,lower=0;
        for (int round=1; round<=5000; ++round) {
            apply<digits>(x,y);
            if (round%20==0) {
                upper=0;
                lower=1.e15;
                for (Id i=0; i<t.size; ++i) {
                    upper=std::max(upper,y[i]/x[i]);
                    lower=std::min(lower,y[i]/x[i]);
                }
                if (upper-lower<upper*1.e-12) break;
            }
            double scale=*std::max_element(y.begin(),y.end());
            for (double& a : y) a/=scale;
            x.swap(y);
        }
        check(lower>0 && upper-lower<upper*1.e-12,"power iteration");
        // W transposed is conjugate to W via flip.
        for (Id i=0; i<t.size; ++i) y[i]=std::sqrt(x[i]*x[flip(i)]);
        double norm=std::sqrt(norm2(y));
        Real marginal(t.base);
        long double full=0,subset=0,mean=0;
        for (Id i=0; i<t.size; ++i) {
            double p=square(y[i]/=norm);
            marginal[i>>t.m]+=p;
            full+=entropy(p);
            mean+=p*std::popcount(i>>t.m);
        }
        for (double p : marginal) subset+=entropy(p);
        double D=energy(y);
        check(rho.back()-D+1.e-9>=lower/(digits ? t.base : 1),"Perron comparison");
        std::cout<<"E "<<t.m<<' '<<digits<<' '<<t.size<<' '<<arcs.size()<<' '
                 <<micro(lower)<<' '<<micro(full)<<' '<<micro(subset)<<' '
                 <<micro(mean)<<' '<<micro(D)<<'\n';
    }

    template<bool digits> Matrix advance(const Matrix& w, bool good_only_complement) const {
        Matrix out(t.size,vector<mpz_class>(t.size));
        for (Id i=0; i<t.size; ++i)
            for (Id j=offsets[i]; j<offsets[i+1]-int(good_only_complement); ++j)
                for (Id k=0; k<t.size; ++k)
                    out[i][k]+=w[arcs[j].dest][k]*(digits ? arcs[j].weight : 1);
        return out;
    }

    // All of the following is exact integer arithmetic. Choose common
    // factors from a finite column and row of W^a. They need not be
    // exact Perron coordinates to certify the numbers of selected words.
    template<bool digits> void blocks() const {
        Matrix a(t.size,vector<mpz_class>(t.size));
        for (Id i=0; i<t.size; ++i) a[i][i]=1;
        Matrix b=a;
        for (int length=1; length<=128; ++length) {
            a=advance<digits>(a,false);
            b=advance<digits>(b,true);
            if (length!=32 && length!=64 && length!=128) continue;
            const int scale=1<<(length/8);
            vector<mpz_class> u(t.size),v(t.size);
            mpz_class c=-1,accepted=0,selected=0;
            for (Id i=0; i<t.size; ++i) {
                u[i]=1+(scale*a[i][0])/a[0][0];
                v[i]=1+(scale*a[0][i])/a[0][0];
            }
            for (Id i=0; i<t.size; ++i) for (Id j=0; j<t.size; ++j) {
                mpz_class count=(a[i][j]-b[i][j])/(u[i]*v[j]);
                if (c<0 || count<c) c=count;
            }
            for (Id i=0; i<t.size; ++i) for (Id j=0; j<t.size; ++j) {
                mpz_class copy=c*u[i]*v[j];
                check(copy+b[i][j]<=a[i][j],"regular set too large");
                accepted+=a[i][j];
                selected+=copy;
            }
            std::cout<<"M "<<t.m<<' '<<digits<<' '<<length<<' '<<c<<' '
                     <<accepted<<' '<<selected<<'\n';
        }
    }
};
}

int main() {
    try {
        for (int m=1; m<=10; ++m) {
            Data g(m);
            Real v(g.t.size);
            for (Id i=0; i<v.size(); ++i) v[i]=1+(i*19u+7u)%173u;
            double norm=std::sqrt(norm2(v));
            for (double& x : v) x/=norm;
            g.energy(v);
            g.stats<false>();
            g.stats<true>();
            if (m<=3) {
                g.blocks<false>();
                g.blocks<true>();
            }
            std::cout.flush();
        }
    } catch (const std::exception& e) {
        std::cerr<<e.what()<<'\n';
        return 1;
    }
}
