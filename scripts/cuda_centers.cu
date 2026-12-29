// Independent reduced CUDA census for a 53-step decimal return. Keep a
// fixed number of extra pairs in the middle. If any carry reaches the
// outer reference, repeat with a larger middle or check the full word.
// Output a row per returning class in the order accepted by
// decimal_splices --review. Its second and third rounds run on the CPU.
#include <cuda_runtime.h>
#include <algorithm>
#include <array>
#include <charconv>
#include <chrono>
#include <iostream>
#include <stdexcept>
#include <string>
#include <vector>
namespace {
using namespace std;
using U = unsigned;
using Index = unsigned long long;
constexpr int period = 53;
struct Cut {
    unsigned char low, high;
    signed char a;
    unsigned char code;
};
void check(bool ok, const char *s) {
    if (!ok)
        throw runtime_error(s);
}
void cuda_check(cudaError_t e) {
    if (e != cudaSuccess)
        throw runtime_error(cudaGetErrorString(e));
}
template <class T> struct Device {
    T *p;
    Device(size_t n) { cuda_check(cudaMalloc(&p, n * sizeof(T))); }
    ~Device() { cudaFree(p); }
    Device(const Device &) = delete;
    Device &operator=(const Device &) = delete;
};
__device__ __forceinline__ U reverse8(U v) {
    U b = __byte_perm(v, 0, 0x0123);
    return ((b >> 4) & 0x0f0f0f0fu) | ((b << 4) & 0xf0f0f0f0u);
}
// Eight decimal digits in one word. The artificial six in each nibble
// turns a carry past nine into a binary carry past fifteen. Remove the
// six only where the sum produced no carry into the next nibble.
__device__ __forceinline__ U plus8(U x, U y, U &carry) {
    U a = x + 0x66666666u;
    U z = a + y + carry;
    carry = z < a;
    U indicators = (((a ^ y ^ z) >> 4) & 0x01111111u) | (carry << 28);
    return z - (0x11111111u ^ indicators) * 6u;
}
template <int N> struct Decimal {
    U digit[N];
    __device__ __forceinline__ U get(int index) const {
        U a = 0;
#pragma unroll
        for (int i = 0; i < N; ++i)
            if (i == index)
                a = digit[i];
        return a;
    }
    __device__ __forceinline__ int at(int i) const { return (get(i >> 3) >> (4 * (i & 7))) & 15; }
    __device__ __forceinline__ void set(int index, int value) {
        int b = 4 * (index & 7);
#pragma unroll
        for (int i = 0; i < N; i++)
            if (i == index / 8)
                digit[i] = (digit[i] & ~(15u << b)) | (U(value) << b);
    }
    __device__ __forceinline__ bool step(int &width, Cut edge, bool full) {
        U carry = edge.code & 1;
        int last = width / 8;
        int shift = (width & 7) * 4;
        Decimal<N> dest;
        U b = get(last);
#pragma unroll
        for (int i = 0; i < N; i++) {
            U a = get(last - 1 - i);
            U y = reverse8(__funnelshift_r(a, b, shift));
            dest.digit[i] = plus8(digit[i], y, carry);
            b = a;
        }
        if (width >= 8 * N)
            return false;
        int h = dest.at(width);
        if (!full) {
            h += edge.a;
            int growth = edge.code >> 1;
            if (h < 0 || h > (growth ? 9 : 0))
                return false;
            dest.set(width, h);
            width += growth;
        } else
            width += h;
        *this = dest;
        return true;
    }
};
enum { no = 0, sums = 1, digits = 2, again = 3 };
template <int R, int N>
__device__ int solve(const Cut *all, int stride, Index index, int m, int options, int begin) {
    Index key = index / options;
    int d = begin + key / period, phase = key % period, q = index % options;
    auto f = all + phase * stride;
    int r = min(R, d), k = d - r, w = 2 * r + m;
    Decimal<N> x{};
    for (int j = 0; j < r; j++) {
        Cut a = f[k + j];
        x.set(j, a.low);
        x.set(w - 1 - j, a.high);
    }
    for (int i = 0; i < m / 2; i++) {
        int t = q % 19;
        q /= 19;
        x.set(r + i, max(0, t - 9));
        x.set(r + m - i - 1, min(t, 9));
    }
    if (m & 1)
        x.set(r + m / 2, q);
    for (int i = 0; i < period; i++) {
        if (!x.step(w, all[phase * stride + k], k == 0))
            return again;
        phase = phase == period - 1 ? 0 : phase + 1;
    }
    bool same = true;
    for (int j = 0; j < r; j++) {
        int a = x.at(j) - f[k + j].low, b = x.at(w - 1 - j) - f[k + j].high;
        if (a + b)
            return no;
        same &= a == 0;
    }
    return same ? digits : sums;
}
template <int R, int N, bool retry>
__global__ void scan(const Cut *all, int stride, Index base, int count, int m, int options,
                     int begin, unsigned char *out) {
    int i = int(blockIdx.x) * blockDim.x + threadIdx.x;
    if (i >= count || (retry && out[i] != again))
        return;
    out[i] = solve<R, N>(all, stride, base + i, m, options, begin);
}

string add(const string &x) {
    int n = x.size(), carry = 0;
    string y(n, '0');
    for (int i = n - 1; i >= 0; i--) {
        carry += x[i] + x[n - 1 - i] - 2 * '0';
        y[i] = char('0' + carry % 10);
        carry /= 10;
    }
    if (carry)
        y.insert(y.begin(), '1');
    return y;
}

vector<Cut> reference(string x, int depth) {
    vector<Cut> cuts(period * (depth + 1));
    string seed = x;
    for (int t = 0; t < period; t++) {
        string y = add(x);
        int n = x.size(), g = y.size() - n;
        auto f = cuts.data() + (depth + 1) * t;
        int a = 0, b = 0;
        for (int i = 0; i <= depth; i++) {
            f[i].a = a;
            f[i].code = 2 * g + b;
            if (i == depth)
                break;
            int low = f[i].low = x[n - 1 - i] - '0', high = f[i].high = x[i] - '0';
            b += low + high;
            check(y[y.size() - 1 - i] - '0' == b % 10, "low digit");
            b /= 10;
            a = 10 * a + low + high - (g ? 10 : 1) * (y[i] - '0');
            check(a >= -1 && a < (g ? 10 : 1), "cut range");
        }
        x.swap(y);
    }
    check(x.compare(0, depth, seed, 0, depth) == 0 &&
              x.compare(x.size() - depth, depth, seed, seed.size() - depth, depth) == 0,
          "no return");
    return cuts;
}
int literal(const Cut *f, int d, int q, int m) {
    string x(2 * d + m, '0');
    for (int j = 0; j < d; j++) {
        x[j] += f[j].high;
        x[x.size() - 1 - j] += f[j].low;
    }
    for (int j = 0; j < m / 2; j++) {
        int t = q % 19;
        q /= 19;
        x[d + j] += min(9, t);
        x[d + m - 1 - j] += max(0, t - 9);
    }
    if (m & 1)
        x[d + m / 2] += q;
    for (int j = 0; j < period; j++)
        x = add(x);
    bool ok = true;
    for (int j = 0; j < d; j++) {
        int a = x[j] - '0' - f[j].high, b = x[x.size() - 1 - j] - '0' - f[j].low;
        if (a + b)
            return no;
        ok &= a == 0;
    }
    return ok ? digits : sums;
}
int number(const char *text, int max) {
    string s = text;
    int n = -1;
    auto end = s.data() + s.size();
    auto [last, ec] = from_chars(s.data(), end, n);
    check(last == end && ec == errc{} && n >= 0 && n <= max, "invalid number");
    return n;
}
void search(string seed, int begin, int end, int lo, int hi) {
    auto start = chrono::steady_clock::now();
    int stride = end + 1;
    auto cuts = reference(seed, end);
    Device<Cut> data(cuts.size());
    cuda_check(cudaMemcpy(data.p, cuts.data(), cuts.size() * sizeof(Cut), cudaMemcpyHostToDevice));
    const int batch = 1 << 22;
    vector<unsigned char> results(batch);
    Device<unsigned char> out(batch);
    for (int m = lo; m <= hi; m++) {
        int options = m % 2 ? 10 : 1;
        for (int k = 0; k < m / 2; k++)
            options *= 19;
        Index total = Index(end - begin + 1) * period * options;
        Index hits = 0, both = 0, full = 0;
        for (Index base = 0; base < total; base += batch) {
            int count = min(Index(batch), total - base);
            int blocks = (count + 127) / 128;
            if (m <= 8)
                scan<13, 7, false>
                    <<<blocks, 128>>>(data.p, stride, base, count, m, options, begin, out.p);
            else
                scan<12, 7, false>
                    <<<blocks, 128>>>(data.p, stride, base, count, m, options, begin, out.p);
            cuda_check(cudaGetLastError());
            scan<23, 10, true>
                <<<blocks, 128>>>(data.p, stride, base, count, m, options, begin, out.p);
            cuda_check(cudaGetLastError());
            cuda_check(cudaMemcpy(results.data(), out.p, count, cudaMemcpyDeviceToHost));
            for (int i = 0; i < count; i++) {
                int value = results[i];
                if (!value)
                    continue;
                Index key = (base + i) / options;
                int d = begin + key / period, t = key % period, q = (base + i) % options;
                if (value == again) {
                    ++full;
                    value = literal(cuts.data() + t * stride, d, q, m);
                }
                if (!value)
                    continue;
                ++hits;
                both += value == digits;
                cout << "F " << d << " " << t << " " << m << " " << q << " " << (value == digits)
                     << "\n";
            }
            if (base % (batch * 16) == 0 || base + count == total)
                cerr << m << " " << base + count << " " << hits << " " << both << " " << full << " "
                     << chrono::duration<double>(chrono::steady_clock::now() - start).count()
                     << endl;
        }
        cout << "D " << m << " " << total << " " << hits << " " << both << endl;
    }
}
} // namespace
int main(int argc, char **argv) try {
    if (argc != 5)
        throw runtime_error("usage: cuda_centers START_DEPTH END_DEPTH MIN_WIDTH MAX_WIDTH < seed");
    int a = number(argv[1], 1000000), d = number(argv[2], 1000000), lo = number(argv[3], 10),
        hi = number(argv[4], 10);
    string x, extra;
    check(1 <= a && a <= d && lo <= hi && bool(cin >> x) && !(cin >> extra) && x.size() >= 2u * d &&
              x.size() <= 2000001 && x[0] != '0' &&
              x.find_first_not_of("0123456789") == string::npos,
          "input");
    search(x, a, d, lo, hi);
    check(bool(cout), "write");
} catch (const exception &e) {
    cerr << e.what() << "\n";
    return 1;
}
