// Bidirectional search in the integer coordinates of the lifted congruence.
// Scope: one overflow, p = 3, 5 or 7, n = k*(2^p-1)^2. See the proof in
// docs/one-overflow-congruence.md. No approximate matches or width bounds.
#include <algorithm>
#include <cstdint>
#include <iostream>
#include <stdexcept>
#include <unordered_map>
#include <vector>

namespace {
using Int = std::int64_t;
struct Key {
    Int A;
    int h, c;
    bool operator==(const Key &) const = default;
};
constexpr Key exterior{0, 0, 0};

struct Hash {
    size_t operator()(Key v) const {
        return v.A*0xd6e8feb86659fd93ULL ^ (2*v.h+v.c)*0xbf58476d1ce4e5b9ULL;
    }
};

struct Side {
    std::vector<Key> keys;
    std::unordered_map<Key, int, Hash> position;
    std::vector<int> parent;
    size_t head = 0;

    void init(Key x) {
        keys.clear();
        position.clear();
        if (position.bucket_count() > 5000) position.rehash(0);
        parent.clear();
        keys.push_back(x);
        position.emplace(x, 0);
        parent.push_back(-1);
        head = 0;
    }
};

struct Search {
    int L, D, B;
    Int n, b, k;
    Side left, right;
    bool hit;
    Key mid;

    explicit Search(int p) : L(1<<(p-1)), D(L-1), B(L+D) {}

    // Return U from A=L V+h+t, U=B^2 V+4L h+4D t.
    Int extent(Key x) const {
        Int a = x.A-x.h;
        int t = a&D;
        return Int(B)*B*((a-t)/L)+4*L*x.h+4*D*t;
    }

    bool valid(Key outer, Key inner, bool first) const {
        int t = outer.h, h = inner.h, C = inner.c;
        Int U = extent(inner), u = extent(outer);
        Int x = U-C+outer.c, y = u-outer.c+C;
        if (U<0 || U>n || u<0 || u>n || x<0 || x>n || y<0 || y>n) return false;
        Int q = x+y;
        int a = (outer.A-outer.h)&D;
        for (int j=L>>1; j; j>>=1) {
            Int low = q+bool(a&j)-b*bool(t&j);
            Int high = q+bool(h&j)-b*bool(t&j);
            if (low<0 || low>n || high<int(first) || high>n) return false;
            q = low+high;
        }
        return q == U+n*C && (!first || C == 1);
    }

    void add(Side &x, const Side &y, Key t) {
        if (x.position.emplace(t, x.keys.size()).second) {
            if (!hit && y.position.contains(t)) {
                hit = true;
                mid = t;
            }
            x.parent.push_back(int(x.head)-1);
            x.keys.push_back(t);
        }
    }

    void forward() {
        bool root = !left.head;
        Key x = left.keys[left.head++];
        int t = x.h;
        for (int c=root; c<2; ++c) {
            // D V+h=z with h in [0,D], including both choices at a tie.
            Int z = k*(2*t+c)-t-x.A;
            Int V = z/D;
            int h = z%D;
            if (h<0) { h+=D; --V; }
            for (; h<=D; h+=D,--V) {
                Key y{L*V+h+t, h, c};
                if (valid(x, y, root)) add(left, right, y);
            }
        }
    }

    void reverse() {
        Key x = right.keys[right.head++];
        int t = (x.A-x.h)&D;
        Int V = (x.A-x.h-t)/L;
        Int a = k*(2*t+x.c)-D*V-x.h-t;
        for (int c=0; c<2; ++c) {
            Key y{a, t, c};
            if (valid(y, x, y==exterior)) add(right, left, y);
        }
    }

    bool search(Int arg, int J) {
        k = arg;
        n = k*B*B;
        b = n+1;
        Int d = J*k*B, z = L*d-2*B*(J/2);
        if (z%(B*B)) throw std::logic_error("residue");
        left.init(exterior);
        right.init({z/(B*B), J/2, J%2});
        hit = false;
        while (left.head<left.keys.size() && right.head<right.keys.size() && !hit) {
            // Either order works. Finish a whole distance layer on the
            // chosen side, stopping at the first common vertex.
            bool dir = left.head<=right.head;
            Side &s = dir ? left : right;
            size_t end = s.keys.size();
            while (s.head<end && !hit) {
                if (dir) forward();
                else reverse();
                if (left.head+right.head>12000000)
                    throw std::runtime_error("resource limit, no result");
            }
        }
        if (!hit) return false;
        std::vector<Key> path;
        for (int i=left.position.at(mid); i>=0; i=left.parent[i]) path.push_back(left.keys[i]);
        std::reverse(path.begin(), path.end());
        for (int i=right.parent[right.position.at(mid)]; i>=0; i=right.parent[i])
            path.push_back(right.keys[i]);
        int w = int(path.size())-1;
        std::cout<<"witness "<<b<<" "<<J<<" "<<d<<" "<<w;
        for (int i=0; i<w; ++i) {
            if (!valid(path[i], path[i+1], i==0)) throw std::logic_error("recovery");
            std::cout<<" "<<extent(path[i])-path[i].c+path[i+1].c;
        }
        for (int i=w; i>0; --i) std::cout<<" "<<extent(path[i])-path[i].c+path[i-1].c;
        std::cout<<'\n';
        return true;
    }
};
}

int main() try {
    int p;
    Int lo, hi;
    while (std::cin>>p>>lo>>hi) {
        if ((p!=3 && p!=5 && p!=7) || lo<1 || hi<lo || hi>25000000)
            throw std::invalid_argument("period or range");
        Search s(p);
        Int targets=0, forward=0, backward=0, hits=0;
        for (Int k=lo; k<=hi; ++k) {
            for (int j=1; j<s.B; ++j) {
                if ((j*k-4*(j/2))%s.B) continue;
                ++targets;
                hits += s.search(k, j);
                forward += s.left.head;
                backward += s.right.head;
            }
        }
        std::cout<<"range "<<p<<" "<<lo<<" "<<hi<<" "<<targets<<" "<<forward
                 <<" "<<backward<<" "<<hits<<std::endl;
    }
    return 0;
} catch (const std::exception &e) {
    std::cerr<<e.what()<<'\n';
    return 1;
}
