// Independent CUDA check of decimal_middle.cpp. Decode mixed-radix
// indices on the device, then add in packed binary-coded decimal.
// Each 32-bit word contains eight digits, lowest digit first.
#include <cuda_runtime.h>
#include <algorithm>
#include <iostream>
#include <stdexcept>
#include <string>
using namespace std;

namespace {
using U = unsigned;
using Count = unsigned long long;
constexpr int words = 6;
__constant__ int schedule[64];

__device__ U reverseEight(U x) {
    U y = __byte_perm(x, 0, 0x0123);
    return ((y & 0x0f0f0f0fu) << 4) | ((y >> 4) & 0x0f0f0f0fu);
}
__device__ U addEight(U a, U b, U &carry) {
    // Adding six before each digit addition makes a binary carry
    // occur exactly at ten. Undo the bias where no carry occurred.
    Count t = Count(a) + 0x66666666u, z = t + b + carry;
    Count noCarry = (~(t ^ b ^ z) & 0x111111110ull) >> 4;
    carry = U(z >> 32);
    return U(z - 6 * noCarry);
}
struct Result {
    Count hits, first;
};

__global__ void search(Count offset, U size, int w, int p, int mark, Result *out) {
    U idx = blockDim.x * blockIdx.x + threadIdx.x;
    if (idx >= size)
        return;
    Count id = offset + idx, v = id;
    U a[words] = {}, z[words];
    for (int i = 0; i < (w + 1) / 2; i++) {
        int j = w - 1 - i;
        U q;
        if (i == j || mark == 0) {
            q = 2 * (v % 10);
            v /= 10;
        } else {
            q = v % 19;
            v /= 19;
        }
        a[i >> 3] |= (q / 2) << (4 * (i & 7));
        a[j >> 3] |= (q - q / 2) << (4 * (j & 7));
    }
    for (int step = 0; step <= p; step++) {
        if (step == p && step != mark)
            break;
        int code = step == p ? 0 : schedule[step];
        U carry = code & 1;
        int high = ((code >> 1) & 15) - 1;
        bool grow = code >= 64;
        if (!w) {
            if (step == p)
                break;
            int y = high + int(carry);
            if (y < 0 || y >= (grow ? 10 : 1))
                return;
            a[0] = y;
            w = int(grow);
            continue;
        }
        int limbs = (w + 7) >> 3, shift = 4 * (limbs * 8 - w);
        U lo = reverseEight(a[limbs - 1]);
        for (int i = 0; i < limbs; i++) {
            U hi = i + 1 < limbs ? reverseEight(a[limbs - 2 - i]) : 0;
            U b = __funnelshift_r(lo, hi, shift);
            if (step == mark && a[i] != b)
                return;
            z[i] = addEight(a[i], b, carry);
            lo = hi;
        }
        if (step == p)
            break;
        Count head = Count(z[limbs - 1]) + (Count(carry) << 32);
        int edge = 32 - shift, top = int(head >> edge) + high;
        if (top < 0 || top >= (grow ? 10 : 1))
            return;
        z[limbs - 1] = U((head & ((1ull << edge) - 1)) | (Count(top) << edge));
        for (int i = 0; i < limbs; i++)
            a[i] = z[i];
        if (grow) {
            if (shift == 0)
                a[limbs] = top;
            ++w;
        }
    }
    atomicMin(&out->first, id);
    atomicAdd(&out->hits, 1ull);
}
void gpu(cudaError_t e) {
    if (e != cudaSuccess)
        throw runtime_error(cudaGetErrorString(e));
}
} // namespace
int main() try {
    gpu(cudaSetDeviceFlags(cudaDeviceScheduleBlockingSync));
    Result *dev;
    gpu(cudaMalloc(&dev, sizeof(Result)));
    string s, b;
    int mark, w;
    while (cin >> s) {
        if (!(cin >> b >> mark >> w) || mark < 0 || mark > int(s.size()) || s.size() < 2 ||
            s.size() > 64 || s.size() != b.size() || s.find_first_not_of("01") != string::npos ||
            w < 0 || w > 12 || w + count(s.begin(), s.end(), '1') > 33)
            throw runtime_error("input");
        int ctrl[64] = {};
        for (int i = 0; i < int(s.size()); i++) {
            int u = b[i] - 'a';
            if (u < 0 || u >= (s[i] == '1' ? 22 : 4))
                throw runtime_error("cut symbol");
            int a = s[i] == '1' ? u / 2 - 1 : -(u / 2);
            ctrl[i] = 64 * (s[i] - '0') + 2 * (a + 1) + (u & 1);
        }
        gpu(cudaMemcpyToSymbol(schedule, ctrl, sizeof(ctrl)));
        Result result{0, ~0ull};
        gpu(cudaMemcpy(dev, &result, sizeof result, cudaMemcpyHostToDevice));
        Count size = 1;
        for (int j = 0; j < (w + 1) / 2; j++)
            size *= (mark == 0 || j == w - 1 - j) ? 10 : 19;
        for (Count i = 0; i < size;) {
            U cap = min<Count>(size - i, 1u << 24);
            search<<<(cap + 127) / 128, 128>>>(i, cap, w, s.size(), mark, dev);
            gpu(cudaGetLastError());
            i += cap;
        }
        gpu(cudaMemcpy(&result, dev, sizeof result, cudaMemcpyDeviceToHost));
        cout << w << " " << size << " " << result.hits << " "
             << (result.hits ? static_cast<long long>(result.first) : -1) << "\n";
    }
    gpu(cudaFree(dev));
} catch (const exception &e) {
    cerr << e.what() << endl;
    return 1;
}
