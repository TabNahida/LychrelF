// Direct CUDA check of all decimal 53-step splices. Each block keeps
// both full integers. No fixed-exterior or middle transition is used.
#include <cuda_runtime.h>
#include <algorithm>
#include <array>
#include <charconv>
#include <chrono>
#include <iostream>
#include <stdexcept>
#include <string>
#include <string_view>
#include <vector>

namespace {
using namespace std;
using Byte = unsigned char;
using U = unsigned;
constexpr int period = 53;
constexpr int batch = 2048;
struct Answer {
    int length, literal;
    Byte middle[period + 2];
};

void gpu(cudaError_t e) {
    if (e != cudaSuccess)
        throw runtime_error(cudaGetErrorString(e));
}
template <class T> struct Device {
    T *p;
    Device(size_t n) { gpu(cudaMalloc(&p, n * sizeof(T))); }
    Device(const Device &) = delete;
    ~Device() { cudaFree(p); }
};

__device__ int carry(const Byte *x, int n, int i) {
    for (int k = i; k > 0; --k) {
        int q = x[k - 1] + x[n - k];
        if (q != 9)
            return q > 9;
    }
    return 0;
}

// One aligned word and the four digits facing it. Byte permutation
// discards any padding in the final partially filled word.
__device__ __forceinline__ U sums(const U *a, int n, int j, U selector) {
    int k = n / 4 - j - 1;
    return a[j] + __byte_perm(a[k], a[k + 1], selector);
}

__global__ void literal(const Byte *frames, int depth, Byte *space, int stride, int start,
                        int options, int m, Answer *out) {
    int task = start + blockIdx.x, q = task % options, id = task / options;
    int phase = id % period, d = 1 + id / period;
    int lane = threadIdx.x, n = 2 * d + m;
    auto lo = frames + phase * (2 * depth), hi = lo + depth;
    auto x = space + size_t(blockIdx.x) * 2 * stride, y = x + stride;
    for (int i = lane; i < d; i += blockDim.x) {
        x[i] = lo[i];
        x[n - 1 - i] = hi[i];
    }
    if (!lane) {
        if (m == 1)
            x[d] = q;
        if (m == 2) {
            // Use the opposite split from the reduced CPU search.
            x[d] = max(0, q - 9);
            x[d + 1] = q - x[d];
        }
    }
    __shared__ int next[2];
    __syncthreads();
    for (int t = 0; t < period; ++t) {
        const U *a = reinterpret_cast<const U *>(x);
        U selector = 0x0123u + 0x1111u * (n & 3);
        for (int j = lane; 4 * j < n; j += blockDim.x) {
            int i = 4 * j;
            if (i + 4 >= n) {
                int c = carry(x, n, i);
                for (int k = i; k < n; ++k) {
                    int v = x[k] + x[n - 1 - k] + c;
                    y[k] = v % 10;
                    c = v / 10;
                }
                if (c)
                    y[n] = 1;
                next[t & 1] = n + c;
            } else {
                U c = 0;
                if (j) {
                    U prev = sums(a, n, j - 1, selector);
                    c = prev == 0x09090909u ? carry(x, n, i - 4) : prev > 0x09090909u;
                }
                U v = sums(a, n, j, selector);
                // Add a bias of 118 to each byte. The sign bits are the
                // decimal carry bits. Three updates settle four digits.
                U z = v + 0x76767676u + c, h = z & 0x80808080u;
#pragma unroll
                for (int b = 0; b < 3; ++b)
                    h = (z + (h << 1)) & 0x80808080u;
                reinterpret_cast<U *>(y)[j] = v + c + (h << 1) - 10 * (h >> 7);
            }
        }
        __syncthreads();
        n = next[t & 1];
        auto tmp = x;
        x = y;
        y = tmp;
    }
    int mismatch = 0, change = 0;
    for (int i = lane; i < d; i += blockDim.x) {
        mismatch |= (x[i] + x[n - 1 - i]) != (lo[i] + hi[i]);
        change |= x[i] != lo[i];
    }
    int a = __syncthreads_or(mismatch), b = __syncthreads_or(change);
    if (!lane) {
        auto &r = out[blockIdx.x];
        r.length = a ? -1 : n - 2 * d;
        r.literal = !b;
        if (!a)
            for (int i = 0; i < r.length; ++i)
                r.middle[i] = x[n - d - 1 - i];
    }
}

int arg(string_view s, int top) {
    int n = 0;
    auto [p, e] = from_chars(s.data(), s.data() + s.size(), n);
    if (e != errc{} || p != s.data() + s.size() || n < 0 || n > top)
        throw invalid_argument("integer");
    return n;
}

vector<Byte> inputs(string x, int depth) {
    vector<Byte> frames(2 * depth * period);
    const string first = x;
    for (int t = 0; t < period; ++t) {
        int n = int(x.size());
        for (int i = 0; i < depth; i++) {
            frames[(2 * t) * depth + i] = x[n - 1 - i] - '0';
            frames[(2 * t + 1) * depth + i] = x[i] - '0';
        }
        int c = 0;
        string y(n, '0');
        for (int i = n; i-- > 0;) {
            c += x[i] + x[n - 1 - i] - 2 * '0';
            y[i] = char('0' + c % 10);
            c /= 10;
        }
        if (c)
            y.insert(y.begin(), '1');
        x.swap(y);
    }
    if (first.substr(0, depth) != x.substr(0, depth) ||
        first.substr(first.size() - depth) != x.substr(x.size() - depth))
        throw invalid_argument("wrong reference depth");
    return frames;
}

void search(const string &seed, int depth, int low, int high) {
    auto words = inputs(seed, depth);
    int stride = (2 * depth + 2 + period + 8 + 127) & ~127;
    int groups = min(batch, 256 * 1024 * 1024 / stride);
    Device<Byte> frames(words.size()), space(size_t(groups) * 2 * stride);
    Device<Answer> results(groups);
    vector<Answer> row(groups);
    gpu(cudaMemcpy(frames.p, words.data(), words.size(), cudaMemcpyHostToDevice));
    gpu(cudaMemset(space.p, 0, size_t(groups) * 2 * stride));
    auto started = chrono::steady_clock::now();
    for (int m = low; m <= high; ++m) {
        int choices = m == 0 ? 1 : m == 1 ? 10 : 19;
        int total = depth * period * choices, hits = 0, exact = 0;
        for (int start = 0; start < total; start += groups) {
            int count = min(total - start, groups);
            literal<<<count, 512>>>(frames.p, depth, space.p, stride, start, choices, m, results.p);
            gpu(cudaGetLastError());
            gpu(cudaMemcpy(row.data(), results.p, count * sizeof(Answer), cudaMemcpyDeviceToHost));
            for (int j = 0; j < count; j++) {
                auto &r = row[j];
                if (r.length < 0)
                    continue;
                if (r.length < m || r.length > m + period)
                    throw runtime_error("width");
                ++hits;
                exact += r.literal;
                int id = (start + j) / choices;
                cout << "F " << 1 + id / period << " " << id % period << " " << m << " "
                     << (start + j) % choices << " " << r.literal << " ";
                if (!r.length)
                    cout << "-";
                for (int k = 0; k < r.length; k++) {
                    if (r.middle[k] > 9)
                        throw runtime_error("digit");
                    cout << int(r.middle[k]);
                }
                cout << "\n";
            }
            if (start / groups % 256 == 0 || start + count == total)
                cerr << m << " " << start + count << " " << hits << " " << exact << " "
                     << chrono::duration<double>(chrono::steady_clock::now() - started).count()
                     << endl;
        }
        cout << "D " << m << " " << total << " " << hits << " " << exact << endl;
    }
}
} // namespace
int main(int argc, char **argv) try {
    if (argc != 4)
        throw invalid_argument("usage: cuda_splices DEPTH MIN_MIDDLE MAX_MIDDLE < seed");
    int d = arg(argv[1], 1000000), a = arg(argv[2], 2), b = arg(argv[3], 2);
    string word, x;
    if (d < 1 || a > b || !(cin >> word) || (cin >> x) || word.size() < 2u * d ||
        word.size() > 2000001 || word[0] == '0' ||
        word.find_first_not_of("0123456789") != string::npos)
        throw invalid_argument("seed");
    search(word, d, a, b);
    if (!cout)
        throw runtime_error("write");
} catch (const exception &e) {
    cerr << e.what() << "\n";
    return 1;
}
