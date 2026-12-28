#pragma once
// Decimal closed exterior walks. One thread per current cut, preserving
// path multiplicity. See decimal_exterior.py for the independent counts
// and for completion of the last few rows without a lookahead filter.
#include <cuda_runtime.h>
#include <algorithm>
#include <array>
#include <bit>
#include <chrono>
#include <cstdio>
#include <cstdint>
#include <iostream>
#include <map>
#include <stdexcept>
#include <string>
#include <vector>
#include <type_traits>
using namespace std;
namespace exterior {
using U = unsigned;
using Byte = unsigned char;
using Count = unsigned long long;
using Clock = chrono::steady_clock;
constexpr int WIDTH = 64;
constexpr U ALL = (1u << 19) - 1;

void require(bool b, const char *why) {
    if (!b)
        throw runtime_error(why);
}
void gpu(cudaError_t err) {
    if (err != cudaSuccess)
        throw runtime_error(cudaGetErrorString(err));
}
template <class T> struct Device {
    T *p = nullptr;
    Device(size_t n) { gpu(cudaMalloc(&p, n * sizeof(T))); }
    Device(const Device &) = delete;
    ~Device() { cudaFree(p); }
    void copy(const T *data, size_t n) {
        gpu(cudaMemcpy(p, data, n * sizeof(T), cudaMemcpyHostToDevice));
    }
};
struct alignas(16) Plain {
    Byte sym[WIDTH];
};
struct alignas(16) Marked {
    Byte sym[WIDTH];
    Count even;
};
struct Rules {
    // Low bit = incoming low carry. A non-growth symbol is -2*a+c;
    // a growing symbol is 4+2*(a+1)+c for high offset a.
    U arcs[26][19]{};
    U advance[26][19]{}, back[26][19]{};
    void add(int u, int q, int v, int dest) {
        require(0 <= u && u < 26 && q >= 0 && q < 19 && v >= 0 && v < 19 && dest >= 0 && dest < 26,
                "bad arc");
        U &x = arcs[u][q];
        require(x < 65536, "too many moves");
        x = (x << 16) | U(0x8000 | (dest << 5) | v);
        advance[u][q] |= 1u << v;
        back[u][v] |= 1u << q;
    }

    Rules(bool reverse) {
        if (!reverse) {
            for (int u = 0; u < 26; u++)
                for (int q = 0; q < 19; q++)
                    for (int k : {0, 1}) {
                        int vl = q + (u & 1), c = vl / 10;
                        int y = u < 4 ? q + k - 10 * (u >> 1) : ((u - 4) >> 1) - 1 + k;
                        int d = u < 4 ? 2 * k + c : 4 + 2 * (q - 10 * k + 1) + c;
                        if (y >= 0 && y < 10 && (u < 4 || (4 <= d && d < 26)))
                            add(u, q, y + vl % 10, d);
                    }
        } else {
            // Solve the two column equations from the output sum
            // by choosing its split into the high and low digits.
            for (int u = 0; u < 26; u++)
                for (int v = 0; v < 19; v++)
                    for (int y = 0; y < 10; y++) {
                        int x = v - y;
                        if (x < 0 || x > 9)
                            continue;
                        for (int c : {0, 1}) {
                            int q = x + 10 * c - (u & 1);
                            if (q < 0 || q > 18)
                                continue;
                            int offset = u < 4 ? -(u >> 1) : ((u - 4) >> 1) - 1;
                            int z = q + 10 * offset - (u < 4 ? y : 10 * y);
                            if (z < -1 || z >= (u < 4 ? 1 : 10))
                                continue;
                            int d = u < 4 ? c - 2 * z : 4 + c + 2 * (z + 1);
                            add(u, v, q, d);
                        }
                    }
        }
    }
};
struct Dfa {
    vector<U> next;
    vector<U> mask;
    map<U, U> ids;
    U add(U m) {
        auto [it, fresh] = ids.emplace(m, ids.size());
        if (fresh)
            mask.push_back(m);
        return it->second;
    }
    explicit Dfa(const U table[26][19]) {
        add(0);
        add(ALL);
        for (int i = 0; i < 19; i++)
            add(1u << i);
        for (U i = 0; i < mask.size(); i++)
            for (U j = 0; j < 26; j++) {
                U dest = 0;
                for (U a = mask[i]; a; a &= a - 1)
                    dest |= table[j][countr_zero(a)];
                next.push_back(add(dest));
            }
        require(mask.size() < 65536, "too many subsets");
    }
};
__constant__ U d_arcs[26][19];

struct Output {
    U total, fail;
};
__device__ __forceinline__ U extend(U arc, U allowed, U look, const U *dfa) {
    U dest = (arc >> 5) & 31;
    if (!arc || !(allowed >> (arc & 31) & 1))
        return 0;
    U next = dfa[26 * look + dest];
    return next ? (next << 10) | (arc & 1023) : 0;
}
template <class State>
__global__ void grow(const State *input, State *output, Output *status, U length, U limit, int p,
                     const U *back, const U *mask, const U *forward, bool rev) {
    U j = blockDim.x * blockIdx.x + threadIdx.x;
    if (j >= length)
        return;
    const State word = input[j];
    // Intersect the possible first sums with those that can run a full lap.
    U set = 1;
    for (int i = p - 1; i >= 0; --i) {
        set = back[set * 26 + word.sym[i]];
        if (!set)
            return;
    }
    U valid[WIDTH + 1], other[WIDTH];
    State row;
    U work = 0;
    for (U start = mask[set]; start; start &= start - 1) {
        U q = __ffs(start) - 1;
        U t = q + 2;
        valid[p] = 1u << q;
        for (int i = p - 1; i >= 0; --i) {
            t = back[t * 26 + word.sym[i]];
            if (!t)
                break;
            valid[i] = mask[t];
        }
        if (!(mask[t] >> q & 1))
            continue;
        // Every retained output must admit at least one next-layer path.
        // No equality of the endpoints of that extra path is required.
        // A mark is the phase of the destination sum, even on a backtrack.
        Count pending = 0, match = 0;
        U look = 1;
        int i = 0;
        for (;;) {
            while (i < p) {
                // One 64-step marked alternating cut has an unusually large fan-out.
                constexpr U bound = is_same_v<State, Marked> ? (1u << 28) : (1u << 21);
                if (++work > bound) {
                    atomicExch(&status->fail, j + 1);
                    return;
                }
                U arcs = d_arcs[word.sym[i]][q];
                U a = extend(arcs & 65535, valid[i + 1], look, forward);
                U b = extend(arcs >> 16, valid[i + 1], look, forward);
                if (!a) {
                    if (!b)
                        break;
                    a = b;
                } else if (b) {
                    other[i] = b;
                    pending |= 1ull << i;
                }
                row.sym[i] = (a >> 5) & 31;
                q = a & 31;
                look = a >> 10;
                if constexpr (is_same_v<State, Marked>) {
                    U t = rev ? p - 1 - i : ((i + 1 == p) ? 0 : i + 1);
                    match = (match & ~(1ull << t)) | (Count(1 - (q & 1)) << t);
                }
                i++;
            }
            if (i == p) {
                bool keep = true;
                if constexpr (is_same_v<State, Marked>) {
                    row.even = (word.even & match);
                    keep = row.even != 0;
                }
                if (keep) {
                    for (int k = p; k < WIDTH; k++)
                        row.sym[k] = 0;
                    U slot = atomicAdd(&status->total, 1u);
                    if (slot < limit)
                        output[slot] = row;
                    else {
                        atomicExch(&status->fail, j + 1);
                        return;
                    }
                }
            }
            if (!pending)
                break;
            i = 63 - __clzll(pending);
            pending ^= 1ull << i;
            U a = other[i];
            row.sym[i] = (a >> 5) & 31;
            q = a & 31;
            look = a >> 10;
            if constexpr (is_same_v<State, Marked>) {
                U t = rev ? p - 1 - i : ((i + 1 == p) ? 0 : i + 1);
                match = (match & ~(1ull << t)) | (Count(1 - (q & 1)) << t);
            }
            ++i;
        }
    }
}

template <class State> string str(const State &row, int p, bool rev) {
    string bits, labels;
    for (int j = 0; j < p; j++) {
        int u = row.sym[rev ? p - 1 - j : j];
        bits += char('0' + (u >= 4));
        labels += char('a' + (u >= 4 ? u - 4 : u));
    }
    return bits + " " + labels;
}

template <class State> struct Scan {
    int p, depth;
    bool reverse;
    U cap;
    Rules rules;
    Dfa forward, backward;
    Device<U> forwardD, backD, masks;
    Device<Output> stats{1};
    Device<State> a, b;

    Clock::time_point start = Clock::now();
    Count walked = 0, selected = 0, skipped = 0, hits = 0, batches = 0, maxwidth = 0;
    int height = 0;
    vector<Count> widths;
    Scan(int p, int d, bool rev, U cap)
        : p(p), depth(d), reverse(rev), cap(cap), rules(rev), forward(rules.advance),
          backward(rules.back), forwardD(forward.next.size()), backD(backward.next.size()),
          masks(backward.mask.size()), a(cap), b(cap), widths(d + 1) {
        gpu(cudaMemcpyToSymbol(d_arcs, rules.arcs, sizeof rules.arcs));
        forwardD.copy(forward.next.data(), forward.next.size());
        backD.copy(backward.next.data(), backward.next.size());
        masks.copy(backward.mask.data(), backward.mask.size());
    }

    double elapsed() const { return chrono::duration<double>(Clock::now() - start).count(); }
    void search(U n) {
        ++batches;
        for (int h = 1; n; ++h) {
            height = max(h, height);
            widths[h] += n;
            walked += n;
            maxwidth = max<Count>(maxwidth, n);
            if (h == depth) {
                hits += n;
                require(hits <= 500000, "many survivors");
                vector<State> v(n);
                gpu(cudaMemcpy(v.data(), a.p, n * sizeof(State), cudaMemcpyDeviceToHost));
                for (const auto &r : v) {
                    cout << "F " << str(r, p, reverse);
                    if constexpr (is_same_v<State, Marked>)
                        cout << " " << r.even;
                    cout << "\n";
                }
                break;
            }
            gpu(cudaMemset(stats.p, 0, sizeof(Output)));
            grow<<<(n + 127) / 128, 128>>>(a.p, b.p, stats.p, n, cap, p, backD.p, masks.p,
                                           forwardD.p, reverse);
            gpu(cudaGetLastError());
            Output x;
            gpu(cudaMemcpy(&x, stats.p, sizeof x, cudaMemcpyDeviceToHost));
            if (x.fail || x.total > cap) {
                State bad;
                U id = x.fail ? x.fail - 1 : 0;
                gpu(cudaMemcpy(&bad, a.p + id, sizeof bad, cudaMemcpyDeviceToHost));
                cerr << "failed at " << selected << " " << h << " in " << n << " out " << x.total
                     << " source " << str(bad, p, reverse) << endl;
                throw runtime_error("work cap");
            }
            n = x.total;
            swap(a.p, b.p);
            if (h % 500 == 0 || (h % 100 == 0 && n > 50000))
                cerr << h << " " << n << " " << walked << " " << elapsed() << endl;
        }

        if (batches < 4 || batches % 10 == 0)
            cerr << p << " " << batches << " " << selected << " " << walked << " " << height << " "
                 << maxwidth << " " << elapsed() << endl;
    }
};
} // namespace exterior
