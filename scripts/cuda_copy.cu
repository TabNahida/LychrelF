// Read all 19^k middle states backwards through the observed growth bits.
// The two optimizations and all states are separate in this CUDA audit.
#include <cuda_runtime.h>
#include <algorithm>
#include <fstream>
#include <iostream>
#include <stdexcept>
#include <string>
#include <vector>
namespace {
using Byte = unsigned char;
using Index = unsigned;

void cudaOK(cudaError_t error) {
    if (error != cudaSuccess)
        throw std::runtime_error(cudaGetErrorString(error));
}
template <class T> struct Buffer {
    T *p;
    explicit Buffer(Index count) { cudaOK(cudaMalloc(&p, sizeof(T) * count)); }
    Buffer(const Buffer &) = delete;
    Buffer &operator=(const Buffer &) = delete;
    ~Buffer() { cudaFree(p); }
};

__global__ void init(uint2 *__restrict__ x, uint2 *__restrict__ move, const Byte *costs, Index n,
                     Index k) {
    Index j = blockIdx.x * blockDim.x + threadIdx.x;
    if (j >= n)
        return;
    x[j] = make_uint2(0, costs[j % 6859]);
    // Encode each decimal side as an integer and perform the full addition.
    unsigned h = 0, l = 0, m = 1;
    for (unsigned t = 0, z = j; t < k; t++, z /= 19) {
        h = 10 * h + z % 19;
        l += m * (z % 19);
        m *= 10;
    }
    for (unsigned e = 0; e < 2; e++) {
        uint2 a;
        for (unsigned b = 0; b < 2; b++) {
            unsigned high = h + b, low = l;
            unsigned d = e | (high >= m);
            if (!e && d)
                low *= 10;
            unsigned div = d ? m : m / 10;
            unsigned to = 0, p = 1;
            for (unsigned t = 0; t < k; t++) {
                to += p * (high / div % 10 + low % 10);
                p *= 19;
                low /= 10;
                div /= 10;
            }
            if (!b)
                a.x = 2 * to + d;
            else
                a.y = 2 * to + d;
        }
        move[e * n + j] = a;
    }
}
__global__ void step(const uint2 *__restrict__ a, uint2 *__restrict__ b,
                     const uint2 *__restrict__ table, const Byte *bits, Index n, const Index *base,
                     Index off) {
    Index j = blockIdx.x * blockDim.x + threadIdx.x;
    if (j >= n)
        return;
    unsigned e = bits[*base - off - 1];
    uint2 z = table[e * n + j];
    uint2 l = a[z.x >> 1], r = a[z.y >> 1];
    b[j] = make_uint2(max(l.x + (z.x & 1), r.x + (z.y & 1)),
                      max(l.y + 5 * (z.x & 1), r.y + 5 * (z.y & 1)));
}
__global__ void shift(Index *base, Index span) { *base -= span; }
__global__ void maximum(const uint2 *__restrict__ a, Index n, uint2 *out) {
    unsigned j = blockIdx.x * blockDim.x + threadIdx.x;
    uint2 v = j < n ? a[j] : make_uint2(0, 0);
    for (unsigned d = 16; d; d >>= 1) {
        v.x = max(v.x, __shfl_down_sync(0xffffffff, v.x, d));
        v.y = max(v.y, __shfl_down_sync(0xffffffff, v.y, d));
    }
    if (!(threadIdx.x % 32)) {
        atomicMax(&out->x, v.x);
        atomicMax(&out->y, v.y);
    }
}
void run(Index k, const std::string &costs, std::string bits) {
    Index n = 1, t = bits.size();
    for (Index i = 0; i < k; i++)
        n *= 19;
    for (auto &c : bits)
        c -= '0';
    const Index l = t;
    cudaStream_t stream;
    cudaOK(cudaStreamCreateWithFlags(&stream, cudaStreamNonBlocking));
    Buffer<Byte> C(6859), tape(t);
    Buffer<Index> base(1);
    Buffer<uint2> a(n), b(n), table(n * 2), out(1);
    cudaOK(cudaMemcpy(C.p, costs.data(), 6859, cudaMemcpyHostToDevice));
    cudaOK(cudaMemcpy(tape.p, bits.data(), t, cudaMemcpyHostToDevice));
    cudaOK(cudaMemcpy(base.p, &t, sizeof(t), cudaMemcpyHostToDevice));
    cudaOK(cudaDeviceSynchronize());
    Index blocks = (n + 255) / 256;
    init<<<blocks, 256, 0, stream>>>(a.p, table.p, C.p, n, k);
    cudaOK(cudaGetLastError());

    constexpr Index span = 128;
    auto launch = [&](Index i) {
        step<<<blocks, 256, 0, stream>>>(i % 2 ? b.p : a.p, i % 2 ? a.p : b.p, table.p, tape.p, n,
                                         base.p, i);
        cudaOK(cudaGetLastError());
    };
    auto report = [&](Index i) {
        cudaOK(cudaMemsetAsync(out.p, 0, sizeof(uint2), stream));
        maximum<<<blocks, 256, 0, stream>>>(i % 2 ? b.p : a.p, n, out.p);
        cudaOK(cudaGetLastError());
        uint2 v;
        cudaOK(cudaMemcpyAsync(&v, out.p, sizeof(v), cudaMemcpyDeviceToHost, stream));
        cudaOK(cudaStreamSynchronize(stream));
        std::cout << i << " " << v.x << " " << int(v.y) - int(3 * i) << std::endl;
    };
    if (l >= span) {
        cudaGraph_t graph;
        cudaGraphExec_t exec;
        cudaOK(cudaStreamSynchronize(stream));
        cudaOK(cudaStreamBeginCapture(stream, cudaStreamCaptureModeThreadLocal));
        for (Index i = 0; i < span; i++)
            launch(i);
        shift<<<1, 1, 0, stream>>>(base.p, span);
        cudaOK(cudaGetLastError());
        cudaOK(cudaStreamEndCapture(stream, &graph));
        cudaOK(cudaGraphInstantiate(&exec, graph, 0));
        for (Index i = 0; i < l / span; i++) {
            cudaOK(cudaGraphLaunch(exec, stream));
            if (i % 128 == 127)
                cudaOK(cudaStreamSynchronize(stream));
        }
        cudaOK(cudaStreamSynchronize(stream));
        cudaOK(cudaGraphExecDestroy(exec));
        cudaOK(cudaGraphDestroy(graph));
    }
    for (Index i = 0; i < l % span; i++)
        launch(i);
    report(l);
    cudaOK(cudaStreamDestroy(stream));
}
} // namespace
int main(int argc, char **argv) try {
    if (argc != 4)
        throw std::runtime_error("usage: cuda_copy PAIRS ORBIT PRICES");
    std::string title, bits, price(6859, '\0'), arg = argv[1];
    std::ifstream f(argv[2]), g(argv[3], std::ios::binary);
    f >> title >> bits;
    if (title != "growth" || bits.size() > 10000000 || bits.empty() ||
        bits.find_first_not_of("01") != bits.npos || arg.size() != 1 || arg[0] < '3' ||
        arg[0] > '5' || !g.read(price.data(), 6859) || g.peek() != EOF || g.bad() ||
        std::any_of(price.begin(), price.end(), [](unsigned char c) { return c > 10; }))
        throw std::runtime_error("invalid input");
    run(arg[0] - '0', price, bits);
} catch (const std::exception &e) {
    std::cerr << e.what() << '\n';
    return 1;
}
