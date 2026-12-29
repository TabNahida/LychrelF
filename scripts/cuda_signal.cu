// Heuristic discovery of real neutral histories. Only the independently
// replayed integer inputs enter the proofs. One thread tracks 128 sums in
// five bit planes (least significant bit first, exterior on the left).
#include <cstdio>
#include <cstdlib>
#include <cstdint>
#include <map>
#include <set>
#include <tuple>
#include <utility>
#include <iostream>
#include <vector>
#include <algorithm>
#include <string>
#include <cuda_runtime.h>
using namespace std;
using I = unsigned long long;
using V = unsigned;
// Time t is bit t. W starts with a growth and ends with four flats.
constexpr I W = 437728387877525ull;
constexpr I mask = (1ull << 53) - 1;
__device__ __host__ I noise(I n) {
    n += 0x9e3779b97f4a7c15ULL;
    n = (n ^ (n >> 30)) * 0xbf58476d1ce4e5b9ULL;
    n = (n ^ (n >> 27)) * 0x94d049bb133111ebULL;
    return n ^ (n >> 31);
}
struct Mark {
    I key, f, s;
};
#define GPU(expr)                                                                                  \
    do {                                                                                           \
        auto err = (expr);                                                                         \
        if (err != cudaSuccess) {                                                                  \
            fprintf(stderr, "cuda %s\n", cudaGetErrorString(err));                                 \
            exit(2);                                                                               \
        }                                                                                          \
    } while (0)
constexpr int P = 4;
// Carry lookahead in one machine word: g marks >=10, p marks 9.
__device__ V carries(V g, V p, V &e) {
    V t = (p | g) + g, v = t + e;
    e = (t < g) | (v < t);
    return p ^ v;
}
struct Planes {
    V a, b, c, d, e;
    // split q into ordinary digits, carry generators and propagators
    __device__ void split() {
        e |= d & (b | c);
        d ^= e & (b | c);
        c ^= e & ~b;
        b ^= e;
    }
    __device__ void emit(V k, V &x, V &y, V &z, V &t) {
        x = a ^ k;
        V m = a & k;
        t = d & ~m;
        m &= ~d;
        y = b ^ m;
        m &= b;
        z = c ^ m;
        t |= m & c;
    }
    __device__ static V add(V x, V y, V &k) {
        V v = x ^ y ^ k;
        k = (x & y) | (k & (x ^ y));
        return v;
    }
    __device__ static V advance(V x, V bit, V &cin) {
        V h = bit ? x * 2 + cin : x;
        cin = x >> 31;
        return h;
    }
    __device__ void update(V lo, V hi, V inc, V &r, V &s, V &t, V &u) {
        V x, y, z, w, h, i, j, k;
        emit(lo, x, y, z, w);
        emit(hi, h, i, j, k);
        h = advance(h, inc, r);
        i = advance(i, inc, s);
        j = advance(j, inc, t);
        k = advance(k, inc, u);
        V carry = 0;
        a = add(x, h, carry);
        b = add(y, i, carry);
        c = add(z, j, carry);
        d = add(w, k, carry);
        e = carry;
    }
};
__device__ I evolve(Planes (&p)[P]) {
    I bits = 0;
#pragma unroll 1
    for (int j = 0; j < 53; ++j) {
        V hs[P], e = 0;
#pragma unroll
        for (int i = P - 1; i >= 0; --i) {
            p[i].split();
            hs[i] = __brev(carries(__brev(p[i].e), __brev(p[i].a & p[i].d), e));
        }
        // A neutral boundary requires this carry to complement the
        // one coming out of the reflected half.
        V v = e ^ 1;
        bits |= I(v) << j;
        V inc = W >> j & 1, r = v, t = v, s = 0, u = 0;
#pragma unroll
        for (int i = 0; i < P; i++) {
            V lo = carries(p[i].e, p[i].a & p[i].d, v);
            p[i].update(lo, hs[i], inc, r, s, u, t);
        }
    }
    return bits;
}

constexpr V capacity = 1u << 20;
constexpr I target = 5324210395829417ull;
constexpr I filter = 4575077639676613ull;
__device__ __host__ V letter(I key, int i, bool bank) {
    return bank && !i ? 8 : noise(key * 23 + i) % 19;
}
__global__ void seek(Mark *out, V *total, I start, V size, bool bank) {
    V t = blockIdx.x * blockDim.x + threadIdx.x;
    if (t >= size)
        return;
    I key = start + t;
    Planes p[P] = {};
    for (int i = 0; i < (bank ? 20 : 15); i++) {
        V q = letter(key, i, bank), v = 1u << i;
        auto &z = p[0];
        z.a |= (q & 1) ? v : 0;
        z.b |= (q & 2) ? v : 0;
        z.c |= (q & 4) ? v : 0;
        z.d |= (q & 8) ? v : 0;
        z.e |= (q & 16) ? v : 0;
    }
    I f = evolve(p);
    if (bank && ((f ^ target) & filter))
        return;
    I s = evolve(p);
    if (bank ? (f ^ s) == mask : __popcll(f ^ s) >= 46) {
        V j = atomicAdd(total, 1u);
        if (j < capacity)
            out[j] = {key, f, s};
    }
}
string show(I key, bool bank) {
    string y;
    for (int i = 0; i < (bank ? 20 : 15); i++)
        y += char(65 + letter(key, i, bank));
    return y;
}
string seq(I x) {
    string s;
    for (int i = 0; i < 53; i++)
        s += char(48 + int(x >> i & 1));
    return s;
}

// Independent ordinary digit and carry loops on the CPU for each retained key.
struct Flank {
    unsigned char a[256]{};
    int n = 0;
    int step(int g) {
        int m = 0;
        while (m < n && a[m] == 9)
            ++m;
        int c = m == n || a[m] < 9;
        int e = c, u = 0;
        unsigned char b[256]{};
        if (g)
            b[0] = 9 * c;
        for (int i = n - 1; i >= 0; --i) {
            int q = a[i] + u;
            b[i + g] = q % 10;
            u = q / 10;
        }
        if (u + c != 1)
            abort();
        for (int i = 0; i < n; i++) {
            int q = a[i] + e;
            e = q / 10;
            a[i] = b[i] + q % 10;
        }
        if (g) {
            a[n] = b[n] + e;
            ++n;
        } else if (e)
            a[n++] = 1;
        return c;
    }
    I run() {
        I x = 0;
        for (int j = 0; j < 53; ++j)
            x |= I(step((W >> j) & 1)) << j;
        return x;
    }
};
void audit(const Mark &m, bool bank) {
    Flank z;
    for (char x : show(m.key, bank))
        z.a[z.n++] = x - 'A';
    if (z.run() != m.f || z.run() != m.s) {
        cerr << "device disagreement " << m.key << "\n";
        exit(3);
    }
}
bool admits(I f) {
    __int128_t z = 0;
    for (int i = 0; i < 53; ++i) {
        const int d = (W >> i & 1) ? 10 : 1;
        if (z % d)
            return false;
        const int h = int(f >> i & 1) - int(target >> i & 1);
        z = z / d * (d + 1) + __int128_t(476837158203125ll) * h;
    }
    return z % 2 == 0;
}
void report(Mark m, bool bank) {
    cout << m.key << " " << show(m.key, bank) << " " << seq(m.f) << seq(m.s) << "\n";
}
void choose(const vector<Mark> &v, bool bank) {
    if (bank) {
        set<I> seen;
        for (auto m : v)
            if (admits(m.f) && seen.insert(m.f).second)
                report(m, true);
    } else {
        constexpr I pick = I(1) << 51;
        map<pair<I, I>, Mark> seen;
        for (auto m : v) {
            if (!((m.f ^ m.s) & pick))
                continue;
            auto pos = seen.emplace(make_pair(m.f & ~pick, m.s & ~pick), m);
            Mark h = pos.first->second;
            if ((m.f ^ h.f) == pick && (m.s ^ h.s) == pick) {
                report((h.f & pick) ? m : h, false);
                report((h.f & pick) ? h : m, false);
                return;
            }
        }
    }
}
int main(int argc, char **argv) {
    if (argc != 2 || (string(argv[1]) != "pair" && string(argv[1]) != "bank")) {
        cerr << "usage: cuda_signal pair|bank\n";
        return 1;
    }
    const bool bank = string(argv[1]) == "bank";
    constexpr V size = 1u << 26;
    const I end = I(1) << (bank ? 35 : 27);
    Mark *out = nullptr;
    V *total = nullptr;
    GPU(cudaMalloc(&out, capacity * sizeof(Mark)));
    GPU(cudaMalloc(&total, sizeof(V)));
    vector<Mark> hits;
    for (I start = 0; start < end; start += size) {
        GPU(cudaMemset(total, 0, sizeof(V)));
        seek<<<size / 128, 128>>>(out, total, start, size, bank);
        GPU(cudaGetLastError());
        V b;
        GPU(cudaMemcpy(&b, total, sizeof(V), cudaMemcpyDeviceToHost));
        if (b > capacity) {
            cerr << "overflow\n";
            return 2;
        }
        size_t first = hits.size();
        hits.resize(first + b);
        if (b)
            GPU(cudaMemcpy(hits.data() + first, out, b * sizeof(Mark), cudaMemcpyDeviceToHost));
    }
    GPU(cudaFree(out));
    GPU(cudaFree(total));
    sort(hits.begin(), hits.end(), [](const Mark &a, const Mark &b) { return a.key < b.key; });
    for (auto m : hits)
        audit(m, bank);
    cerr << end << " sampled, " << hits.size() << " candidates rechecked\n";
    choose(hits, bank);
}
