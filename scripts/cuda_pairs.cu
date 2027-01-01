// The next integer depends only on n and ceil(n/2) opposite sums. Keep
// that state and compute the first unequal digit from the input separately.
// Compare the entire transcript against decimal_orbit and cuda_orbit.
// Consecutive launches, including those in a graph, are stream-ordered.
#include "decimal_seed.hpp"
#include "decimal_frontier.hpp"
#include <memory>
#include <cstdio>
#include <cuda_runtime.h>
#include <algorithm>
#include <charconv>
#include <chrono>
#include <iostream>
#include <stdexcept>
#include <string>
#include <vector>
namespace {
using Byte = unsigned char;
using Index = unsigned;
using Clock = std::chrono::steady_clock;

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
struct Data {
    Index width, matching;
};

// Store only one copy of each opposite sum, indexed from the outside in.
__device__ int val(const Byte *q, int n, int i) {
    int j = min(i, n - 1 - i);
    return j >= 0 ? q[j] : 0;
}
__device__ int carry(const Byte *q, int n, int i, int dir) {
    for (;; i += dir) {
        int v = val(q, n, i);
        if (v != 9)
            return v > 9;
    }
}
__device__ int dig(int r) { return r - (r >= 10 ? 10 : 0); }
// Advance the high-side lookahead only when the next non-nine has
// passed. A long prefix of nines then takes linear comparison time.
__device__ int compare(const Byte *q, int n, int e) {
    int low = 0, k = 0;
    for (int i = 0; i < (n + e) / 2; i++) {
        int j = i - e;
        if (k <= j)
            k = j + 1;
        while (val(q, n, k) == 9)
            ++k;
        int a = val(q, n, i) + low;
        int b = val(q, n, j) + (val(q, n, k) > 9);
        if (dig(a) != dig(b))
            return i;
        low = a >= 10;
    }
    return (n + e) / 2;
}
constexpr int halo = 3, warpWidth = 32 - 2 * halo;
__global__ void warpStep(const Byte *__restrict__ q, Byte *__restrict__ out, Data *rows,
                         const Index *base, Index offset) {
    int t = *base + offset, n = rows[t].width;
    int thread = blockIdx.x * blockDim.x + threadIdx.x;
    int lane = thread & 31;
    // Symmetric sums give the same growth bit when scanned from either end.
    int e = carry(q, n, 0, 1);
    int m = (n + e + 1) / 2;
    for (int p = thread / 32 * warpWidth; p < m; p += gridDim.x * blockDim.x / 32 * warpWidth) {
        int i = p + lane - halo;
        unsigned r = val(q, n, i);
        unsigned g = __ballot_sync(~0u, r > 9);
        unsigned z = __ballot_sync(~0u, r == 9);
        constexpr unsigned mask = (1u << halo) - 1;
        // A warp writes its middle 26 positions. The three extra lanes at
        // each end absorb incoming carries unless all three propagate.
        unsigned a = 0, b = 0;
        if ((z & mask) == mask)
            a = carry(q, n, p - halo - 1, -1);
        if (z >= (~0u << (32 - halo)))
            b = carry(q, n, p + 32 - halo, 1);
        // Add the shifted generate bits to the propagate mask. XOR removes
        // that mask, leaving the carry entering each lane. Reverse the
        // masks for the high side. Unsigned wrap discards the outgoing bit.
        unsigned lo = ((g * 2 + a + z) ^ z) >> lane & 1;
        unsigned f = __brev(z), h = __brev(g);
        unsigned hi = ((h * 2 + b + f) ^ f) >> (31 - lane) & 1;
        // When the integer grows, the opposite digit moves over one lane.
        // The virtual q[-1] = 0 plus the outgoing carry supplies the new 1.
        int d = dig(r + hi);
        int y = __shfl_up_sync(~0u, d, e);
        if (lane >= halo && lane < 32 - halo && i < m)
            out[i] = dig(r + lo) + y;
    }
    if (!thread)
        rows[t + 1] = {Index(n + e), Index(compare(q, n, e))};
}

// One decimal column per byte, least significant first. With a bias
// of 256 - 10, the machine carry is exactly the decimal carry. A byte
// without overflow is in 246..255. Add 10 to its low nibble modulo 16.
// The four nibble corrections cannot carry across byte boundaries.
__device__ unsigned bcd(unsigned x, unsigned c) {
    unsigned z = x + 0xf6f6f6f6u + c;
    return ((z & 0x0f0f0f0fu) + (((z >> 7) & 0x01010101u) * 10u)) & 0x0f0f0f0fu;
}
__device__ unsigned flip(unsigned x) { return __byte_perm(x, 0, 0x0123); }
__device__ __forceinline__ unsigned edge(const Byte *q, int n, int i) {
    unsigned v = 0;
#pragma unroll
    for (int j = 0; j < 4; ++j)
        v |= unsigned(val(q, n, i + j)) << (8 * j);
    return v;
}

__global__ void step(const uint4 *__restrict__ words, uint4 *__restrict__ out, Data *rows,
                     const Index *base, Index offset) {
    const Byte *q = reinterpret_cast<const Byte *>(words);
    int t = *base + offset, n = rows[t].width;
    int thread = blockIdx.x * blockDim.x + threadIdx.x;
    int e = carry(q, n, 0, 1);
    int count = (n + 1) / 2, m = (n + e + 1) / 2;
    constexpr unsigned all9 = 0x09090909u;
    for (int j = thread; 16 * j < m; j += gridDim.x * blockDim.x) {
        int i = 16 * j;
        // Compare a neighbouring group from its nearest end. It
        // propagates an unknown carry only if all four sums are 9.
        // At the centre, edge() reflects valid sums and pads outside n.
        unsigned p = j ? words[j - 1].w : 0;
        uint4 w = i + 16 <= count ? words[j]
                                  : make_uint4(edge(q, n, i), edge(q, n, i + 4), edge(q, n, i + 8),
                                               edge(q, n, i + 12));
        unsigned u = flip(i + 20 <= count ? words[j + 1].x : edge(q, n, i + 16));
        unsigned c = p == all9 ? carry(q, n, i - 5, -1) : unsigned(p > all9);
        unsigned d = u == all9 ? carry(q, n, i + 20, 1) : unsigned(u > all9);
        unsigned x[4] = {w.x, w.y, w.z, w.w}, l[4], h[4];
#pragma unroll
        for (int k = 0; k < 4; ++k) {
            // For a four-column word x the outgoing carry is
            // x + incoming > 0x09090909. Even 18 + 1 fits one byte.
            l[k] = bcd(x[k], c);
            c = x[k] + c > all9;
            unsigned r = flip(x[3 - k]);
            h[3 - k] = flip(bcd(r, d));
            d = r + d > all9;
        }
        // Growth shifts the high digits by one. For i=0 the
        // virtual preceding sum is zero and the carry supplies 1.
        if (e) {
#pragma unroll
            for (int k = 3; k > 0; --k)
                h[k] = (h[k] << 8) | (h[k - 1] >> 24);
            h[0] = (h[0] << 8) | dig((p >> 24) + d);
        }
        // Both buffers hold whole vectors. Excess bytes in the final
        // vector are ignored, including when reading the next step.
        out[j] = make_uint4(l[0] + h[0], l[1] + h[1], l[2] + h[2], l[3] + h[3]);
    }
    if (!thread)
        rows[t + 1] = {Index(n + e), Index(compare(q, n, e))};
}
__global__ void advance(Index *base, Index n) { *base += n; }

// For a guarded run, copy only the neighbourhood of the moving cut.
// Compute the next group on the GPU while the CPU processes the previous
// one. The window is a performance choice. Every access is range checked.
constexpr Index span = 128;
constexpr int window = 512;
__global__ void sample(const uint4 *in, const Data *rows, const Index *base, Index j,
                       const int *anchor, Byte *strip) {
    int k = threadIdx.x;
    int n = rows[*base + j].width;
    strip[window * j + k] = val(reinterpret_cast<const Byte *>(in), n, *anchor + k);
}

struct Batch {
    int start;
    Data rows[span + 1];
    Byte q[span * window];
};
struct HostBatches {
    Batch *p;
    HostBatches() { cudaOK(cudaMallocHost(&p, 2 * sizeof(Batch))); }
    ~HostBatches() { cudaFreeHost(p); }
    HostBatches(const HostBatches &) = delete;
    HostBatches &operator=(const HostBatches &) = delete;
};
struct Protection {
    guard_frontier::Frontier state;
    Buffer<int> start{1};
    Buffer<Byte> strip{window * span};
    HostBatches batches;
    using Closer = int (*)(std::FILE *);
    std::unique_ptr<std::FILE, Closer> file;
    Index processed = 0;
    Clock::time_point began = Clock::now();

    Protection(int depth, int limit, const char *path)
        : state(depth, limit), file(std::fopen(path, "wbx"), std::fclose) {
        if (!file)
            throw std::runtime_error("need a new writable cut file");
    }
    Batch &batch(Index offset) { return batches.p[(offset / span) % 2]; }

    void plan(Index offset, cudaStream_t stream) {
        auto &b = batch(offset);
        // The boundary never moves inward. Reserve space for the full
        // uncertain suffix, even if it reaches the maximum length.
        b.start = state.m + guard_frontier::Frontier::maxlen - window;
        cudaOK(cudaMemcpyAsync(start.p, &b.start, sizeof(int), cudaMemcpyHostToDevice, stream));
    }
    void finish_batch(Index offset, Index count, const Data *rows, cudaStream_t stream) {
        auto &b = batch(offset);
        cudaOK(cudaMemcpyAsync(b.q, strip.p, count * window, cudaMemcpyDeviceToHost, stream));
        cudaOK(cudaMemcpyAsync(b.rows, rows + offset, (count + 1) * sizeof(Data),
                               cudaMemcpyDeviceToHost, stream));
        if (offset)
            consume(offset - span, span);
        cudaOK(cudaStreamSynchronize(stream));
    }
    void consume(Index offset, Index count) {
        if (offset != processed)
            throw std::logic_error("out-of-order batch");
        auto &b = batch(offset);
        Byte record[8 * span];
        int used = 0;
        auto emit = [&](unsigned v, int bytes) {
            for (int j = 0; j < bytes; ++j)
                record[used++] = Byte(v >> (8 * j));
        };
        for (Index i = 0; i < count; ++i) {
            auto in = b.rows[i], out = b.rows[i + 1];
            auto q = [&](int j) {
                if (j < b.start || j >= b.start + window)
                    throw std::runtime_error("cut left the GPU window at " +
                                             std::to_string(processed));
                return int(b.q[i * window + (j - b.start)]);
            };
            guard_frontier::reference(state, q);
            guard_frontier::write_cut(state, q, emit);
            if (out.width - in.width > 1 || in.matching >= in.width / 2 ||
                out.matching >= out.width / 2 ||
                !state.update(q, out.width - in.width, out.matching + 1))
                throw std::runtime_error("no certificate at " + std::to_string(processed + 1));
            ++processed;
            if (processed % 100000 == 0)
                std::cerr << processed << " " << out.width << " " << state.m << " " << state.work
                          << " " << std::chrono::duration<double>(Clock::now() - began).count()
                          << std::endl;
        }
        if (used != int(8 * count) || std::fwrite(record, 8, count, file.get()) != count)
            throw std::runtime_error("cut write failed");
    }
    void finish(Index t, Index n, const std::vector<Byte> &host) {
        if (processed != t)
            throw std::runtime_error("incomplete guard");
        guard_frontier::reference(
            state, [&](int i) { return i < int(n) ? int(host[i]) + host[n - 1 - i] : 0; });
        if (std::fclose(file.release()) != 0)
            throw std::runtime_error("cut close failed");
        std::cerr << "checked " << t << " " << n << " " << state.m << " " << state.work << " "
                  << state.layers << "\n";
    }
};

void solve(const std::string &seed, Index t, bool warp, Protection *guard) {
    auto start = Clock::now();
    Index n = seed.size(), cap = (t + n + 1) / 2;
    Buffer<uint4> a((cap + 15) / 16), b((cap + 15) / 16);
    Buffer<Data> table(t + 1);
    Buffer<Index> base(1);
    std::vector<Byte> init((n + 1) / 2);
    for (Index i = 0; i < init.size(); i++)
        init[i] = seed[i] + seed[n - 1 - i] - 2 * '0';
    Index first = 0;
    while (first < n / 2 && seed[first] == seed[n - 1 - first])
        ++first;
    Data begin{n, first};
    cudaOK(cudaMemset(base.p, 0, sizeof(Index)));
    cudaOK(cudaMemcpy(a.p, init.data(), init.size(), cudaMemcpyHostToDevice));
    cudaOK(cudaMemcpy(table.p, &begin, sizeof begin, cudaMemcpyHostToDevice));
    cudaStream_t stream;
    cudaOK(cudaStreamCreate(&stream));
    constexpr Index block = 128;
    Index perBlock = warp ? warpWidth * (block / 32) : 16 * block;
    Index grid = std::min<Index>(1280, (cap + perBlock - 1) / perBlock);
    auto launch = [&](Index j) {
        if (guard) {
            sample<<<1, window, 0, stream>>>(j % 2 ? b.p : a.p, table.p, base.p, j, guard->start.p,
                                             guard->strip.p);
            cudaOK(cudaGetLastError());
        }
        if (warp)
            warpStep<<<grid, block, 0, stream>>>(reinterpret_cast<const Byte *>(j % 2 ? b.p : a.p),
                                                 reinterpret_cast<Byte *>(j % 2 ? a.p : b.p),
                                                 table.p, base.p, j);
        else
            step<<<grid, block, 0, stream>>>(j % 2 ? b.p : a.p, j % 2 ? a.p : b.p, table.p, base.p,
                                             j);
        cudaOK(cudaGetLastError());
    };
    // A batch has even length. Each replay starts from the first buffer.
    if (t >= span) {
        cudaGraph_t graph;
        cudaGraphExec_t exec;
        cudaOK(cudaStreamBeginCapture(stream, cudaStreamCaptureModeThreadLocal));
        for (Index i = 0; i < span; i++)
            launch(i);
        advance<<<1, 1, 0, stream>>>(base.p, span);
        cudaOK(cudaGetLastError());
        cudaOK(cudaStreamEndCapture(stream, &graph));
        cudaOK(cudaGraphInstantiate(&exec, graph, 0));
        for (Index i = 0; i < t / span; i++) {
            if (guard)
                guard->plan(i * span, stream);
            cudaOK(cudaGraphLaunch(exec, stream));
            if (guard)
                guard->finish_batch(i * span, span, table.p, stream);
            if (i % 128 == 127)
                cudaOK(cudaStreamSynchronize(stream));
        }
        cudaOK(cudaStreamSynchronize(stream));
        cudaOK(cudaGraphExecDestroy(exec));
        cudaOK(cudaGraphDestroy(graph));
    }
    Index left = t % span;
    if (guard && left)
        guard->plan(t - left, stream);
    for (Index i = 0; i < left; ++i)
        launch(i);
    if (guard) {
        if (left)
            guard->finish_batch(t - left, left, table.p, stream);
        guard->consume(t - (left ? left : span), left ? left : span);
    }
    cudaOK(cudaStreamSynchronize(stream));
    cudaOK(cudaStreamDestroy(stream));

    std::vector<Data> rows(t + 1);
    cudaOK(cudaMemcpy(rows.data(), table.p, sizeof(Data) * (t + 1), cudaMemcpyDeviceToHost));
    Index m = rows[t].width, prev = rows[t - 1].width;
    if (m < n || m > n + t || prev < n || prev > m)
        throw std::runtime_error("bad width");
    std::vector<Byte> before((prev + 1) / 2), after((m + 1) / 2), host(m);
    cudaOK(cudaMemcpy(before.data(), t % 2 ? a.p : b.p, before.size(), cudaMemcpyDeviceToHost));
    cudaOK(cudaMemcpy(after.data(), t % 2 ? b.p : a.p, after.size(), cudaMemcpyDeviceToHost));
    int c = 0;
    for (Index i = 0; i < prev; i++) {
        int v = before[std::min(i, prev - 1 - i)] + c;
        host[i] = v % 10;
        c = v / 10;
    }
    if (prev + c != m)
        throw std::runtime_error("final carry");
    if (c)
        host[prev] = 1;
    for (Index i = 0; i < after.size(); i++)
        if (host[i] + host[m - 1 - i] != after[i])
            throw std::runtime_error("final sum");
    if (guard)
        guard->finish(t, m, host);
    Index last = 0;
    while (last < m / 2 && host[last] == host[m - 1 - last])
        ++last;
    if (last != rows[t].matching)
        throw std::runtime_error("final disagreement");
    std::string growth(t, '0'), border;
    border.reserve(t + 1);
    std::vector<Index> histogram, hits;
    for (Index i = 0; i <= t; i++) {
        auto [size, match] = rows[i];
        if ((i ? size - rows[i - 1].width > 1 : size != n) || match > size / 2)
            throw std::runtime_error("invalid digit report");
        if (i)
            growth[i - 1] += size - rows[i - 1].width;
        if (match == size / 2) {
            hits.push_back(i);
            border += '-';
        } else {
            if (match < 26)
                border.push_back('A' + match);
            else if (match < 52)
                border.push_back('a' + match - 26);
            else {
                border.push_back('[');
                border.append(std::to_string(match));
                border.push_back(']');
            }
            if (match >= histogram.size())
                histogram.resize(match + 1);
            ++histogram[match];
        }
    }
    std::cerr << "CUDA " << std::chrono::duration<double>(Clock::now() - start).count()
              << " seconds\n";
    std::cout << "growth " << growth << "\nhits";
    for (auto k : hits)
        std::cout << " " << k;
    std::cout << "\nmismatch";
    for (auto k : histogram)
        std::cout << " " << k;
    std::cout << "\nfirst " << border << "\nlast ";
    for (Index i = m; i > 0; --i)
        std::cout.put('0' + host[i - 1]);
    std::cout << std::endl;
    if (!std::cout)
        throw std::runtime_error("write error");
}
} // namespace
int main(int argc, char **argv) try {
    bool warp = argc == 4 && std::string(argv[3]) == "--warp";
    bool protect = argc == 7 && std::string(argv[3]) == "--guard";
    bool depthMode = argc == 7 && std::string(argv[3]) == "--depth";
    bool reference = argc == 7 && std::string(argv[3]) == "--reference";
    if (argc != 3 && !warp && !protect && !depthMode && !reference)
        throw std::invalid_argument(
            "usage: cuda_pairs (SEED|-) STEPS [--warp | --guard ZEROS LIMIT NEW_CUTS | "
            "--depth PAIRS LIMIT NEW_CUTS | --reference PAIRS LIMIT NEW_CUTS]");
    std::string arg = argv[2], seed = orbit_digits::read_seed(argv[1]);
    Index t = 0;
    auto [end, error] = std::from_chars(arg.data(), arg.data() + arg.size(), t);
    if (seed.empty() || seed[0] == '0' || seed.size() > 100000000 ||
        seed.find_first_not_of("0123456789") != std::string::npos || error != std::errc{} ||
        end != arg.data() + arg.size() || !t || t > 100000000)
        throw std::invalid_argument("invalid seed or steps");
    cudaOK(cudaSetDeviceFlags(cudaDeviceScheduleBlockingSync));
    std::unique_ptr<Protection> guard;
    if (protect || depthMode || reference) {
        if (protect && seed != "196")
            throw std::invalid_argument("guard requires seed 196");
        // The original --guard convention counts zeros after 7,18,7. For
        // ordinary checkpoints require disjoint readings. In --reference
        // the short reference can repeat sums across its centre. The
        // family it protects still consists of words of width >= 2*depth.
        int depth = guard_frontier::positive(argv[4], 100000000) + (protect ? 3 : 0);
        if (depthMode && 2u * depth > seed.size())
            throw std::invalid_argument("overlapping checkpoint ends");
        if (reference && unsigned(depth) > seed.size())
            throw std::invalid_argument("depth exceeds reference width");
        int limit = guard_frontier::positive(argv[5], 65536);
        guard = std::make_unique<Protection>(depth, limit, argv[6]);
    }
    solve(seed, t, warp, guard.get());
} catch (const std::exception &e) {
    std::cerr << e.what() << "\n";
    return 1;
}
