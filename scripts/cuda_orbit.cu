// Independent decimal reverse-and-add on a CUDA device.
// Carries are obtained by scanning back to the nearest non-nine sum.
// Consecutive launches, including those in a graph, are stream-ordered.
#include <cuda_runtime.h>
#include <algorithm>
#include <charconv>
#include <chrono>
#include <iostream>
#include <fstream>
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

// Validate optional cut records against the literal reference. The other
// verifier checks their use in the proof for arbitrary middle strings.
__device__ int digitSum(const Byte *input, Index n, Index j) {
    return j < n ? input[j] + input[n - 1 - j] : 0;
}
__device__ bool valid(const Byte *in, Index n, const Byte *p) {
    Index m = p[0] + 256u * p[1] + 65536u * p[2] + 16777216u * p[3];
    Index r = p[4] + 256u * p[5];
    if (!m || m > 10000003 || r >= m)
        return false;
    Index j = m - 1 - r;
    for (Index k = m - 1; k > j; k--)
        if (digitSum(in, n, k) != 9)
            return false;
    if (p[6] == 9 || p[6] != digitSum(in, n, j))
        return false;
    while (j > 0 && digitSum(in, n, j - 1) == 9)
        --j;
    return p[7] == (j > 0 && digitSum(in, n, j - 1) > 9);
}

__global__ void orbit(const Byte *__restrict__ input, Byte *__restrict__ out, Data *report,
                      const Index *base, Index step, const Byte *cuts, Index *failed) {
    Index t = *base + step;
    Index n = report[t].width;
    Index first = blockIdx.x * blockDim.x + threadIdx.x;
    if (first == 0) {
        Index k = 0;
        while (k < n / 2 && input[k] == input[n - 1 - k])
            ++k;
        report[t].matching = k;
        if (cuts && !valid(input, n, cuts + 8 * t))
            *failed = 1;
    }
    for (Index i = first; i < n; i += blockDim.x * gridDim.x) {
        int c = 0;
        for (Index j = i; j; --j) {
            int pair = input[j - 1] + input[n - j];
            if (pair == 9)
                continue;
            c = pair >= 10;
            break;
        }
        int total = input[i] + input[n - 1 - i] + c;
        out[i] = total % 10;
        if (i + 1 == n) {
            if (total >= 10)
                out[n] = 1;
            report[t + 1].width = n + (total >= 10);
        }
    }
}

__global__ void advance(Index *base, Index n) { *base += n; }

// The orbit kernel has finished the whole output before this comparison.
// Index zero is always the low digit in both inputs.
struct Match {
    Index high, low, sums;
};
__global__ void compareEnds(const Byte *x, Index n, const Byte *y, const Data *table,
                            const Index *base, Index j, Index period, Match *out) {
    const Index t = *base + j;
    if (t % period)
        return;
    const Index m = table[t].width;
    Index a = n, b = n, c = n;
    for (Index i = threadIdx.x; i < n; i += blockDim.x) {
        if (x[n - 1 - i] != y[m - 1 - i])
            a = min(a, i);
        if (x[i] != y[i])
            b = min(b, i);
        if (digitSum(x, n, i) != digitSum(y, m, i))
            c = min(c, i);
        if (a < n && b < n && c < n)
            break;
    }
    Match &r = out[t / period - 1];
    atomicMin(&r.high, a);
    atomicMin(&r.low, b);
    atomicMin(&r.sums, c);
}

void solve(std::string seed, Index t, const char *path, Index period) {
    auto start = Clock::now();
    Index n = seed.size();
    std::vector<Byte> host(n + t);
    for (Index i = 0; i < n; ++i)
        host[i] = seed[n - i - 1] - '0';
    Buffer<Byte> a(n + t), b(n + t);
    Buffer<Data> table(t + 1);
    Buffer<Index> base(1), failed(1);
    Buffer<Byte> cuts(path ? 8 * t : 1);
    cudaOK(cudaMemset(failed.p, 0, sizeof(Index)));
    if (path) {
        std::ifstream f(path, std::ios::binary);
        std::vector<char> records(8 * t);
        if (!f.read(records.data(), records.size()) || f.peek() != EOF || f.bad())
            throw std::runtime_error("wrong cut file length");
        cudaOK(cudaMemcpy(cuts.p, records.data(), records.size(), cudaMemcpyHostToDevice));
    }
    const Index count = period ? t / period : 0;
    Buffer<Match> matches(count ? count : 1);
    Buffer<Byte> initial(count ? n : 1);
    if (count) {
        cudaOK(cudaMemset(matches.p, 255, sizeof(Match) * count));
        cudaOK(cudaMemcpy(initial.p, host.data(), n, cudaMemcpyHostToDevice));
    }
    Data begin{n, 0};
    cudaOK(cudaMemset(base.p, 0, sizeof(Index)));
    cudaOK(cudaMemcpy(a.p, host.data(), n, cudaMemcpyHostToDevice));
    cudaOK(cudaMemcpy(table.p, &begin, sizeof begin, cudaMemcpyHostToDevice));
    cudaStream_t stream;
    cudaOK(cudaStreamCreate(&stream));
    constexpr Index span = 128, block = 128;
    Index grid = std::min<Index>(1024, (n + t + block - 1) / block);
    auto launch = [&](Index j) {
        orbit<<<grid, block, 0, stream>>>(j % 2 ? b.p : a.p, j % 2 ? a.p : b.p, table.p, base.p, j,
                                          path ? cuts.p : nullptr, failed.p);
        cudaOK(cudaGetLastError());
        if (count) {
            compareEnds<<<1, 256, 0, stream>>>(initial.p, n, j % 2 ? a.p : b.p, table.p, base.p,
                                               j + 1, period, matches.p);
            cudaOK(cudaGetLastError());
        }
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
            cudaOK(cudaGraphLaunch(exec, stream));
            if (i % 128 == 127)
                cudaOK(cudaStreamSynchronize(stream));
        }
        cudaOK(cudaStreamSynchronize(stream));
        cudaOK(cudaGraphExecDestroy(exec));
        cudaOK(cudaGraphDestroy(graph));
    }
    for (Index i = 0; i < t % span; ++i)
        launch(i);
    cudaOK(cudaStreamSynchronize(stream));
    cudaOK(cudaStreamDestroy(stream));
    Index bad;
    cudaOK(cudaMemcpy(&bad, failed.p, sizeof(bad), cudaMemcpyDeviceToHost));
    if (bad)
        throw std::runtime_error("incorrect cut data");
    std::vector<Data> rows(t + 1);
    cudaOK(cudaMemcpy(rows.data(), table.p, (t + 1) * sizeof(Data), cudaMemcpyDeviceToHost));
    Index m = rows[t].width;
    if (m < n || m > n + t)
        throw std::runtime_error("invalid final width");
    cudaOK(cudaMemcpy(host.data(), t % 2 ? b.p : a.p, m, cudaMemcpyDeviceToHost));
    Index last = 0;
    while (last < m / 2 && host[last] == host[m - 1 - last])
        ++last;
    rows[t].matching = last;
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
    if (count) {
        std::vector<Match> values(count);
        cudaOK(cudaMemcpy(values.data(), matches.p, sizeof(Match) * count, cudaMemcpyDeviceToHost));
        for (Index i = 0; i < count; i++) {
            auto [a, b, c] = values[i];
            if (a > n || b > n || c > n || c < std::min(a, b))
                throw std::runtime_error("invalid comparison");
            std::cout << "return " << i + 1 << " " << a << " " << b << " " << c << "\n";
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
    bool cuts = argc == 5 && std::string(argv[3]) == "--cuts";
    bool matches = argc == 5 && std::string(argv[3]) == "--matches";
    if (argc != 3 && !cuts && !matches)
        throw std::invalid_argument(
            "usage: cuda_orbit SEED STEPS [--cuts FILE | --matches PERIOD]");
    std::string arg = argv[2], seed = argv[1];
    Index t = 0;
    auto [end, error] = std::from_chars(arg.data(), arg.data() + arg.size(), t);
    if (seed.empty() || seed[0] == '0' || seed.size() > 1000000 ||
        seed.find_first_not_of("0123456789") != std::string::npos || error != std::errc{} ||
        end != arg.data() + arg.size() || !t || t > 10000000)
        throw std::invalid_argument("invalid seed or steps");
    Index period = 0;
    if (matches) {
        std::string word = argv[4];
        auto [e, ec] = std::from_chars(word.data(), word.data() + word.size(), period);
        if (ec != std::errc{} || e != word.data() + word.size() || !period)
            throw std::invalid_argument("invalid period");
    }
    solve(seed, t, cuts ? argv[4] : nullptr, period);
} catch (const std::exception &e) {
    std::cerr << e.what() << "\n";
    return 1;
}
