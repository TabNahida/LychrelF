// Mark all phases whose input sums have remained even.
#include "exterior_scan.cuh"
namespace {
using namespace exterior;
using State = Marked;
// Stop the CPU necklace recursion seventeen letters early. A device
// lane tries one of the precomputed paths back to the first letter.
constexpr int TAIL = 17;
struct Prefix {
    Byte q[WIDTH - TAIL];
    Byte period;
};
struct Tail {
    Byte q[TAIL];
};
struct Job {
    U left, first, n;
};
struct Census {
    U byGain[WIDTH + 1];
    U total;
};
__global__ void seeds(const Prefix *left, const Tail *right, const Job *jobs, U n, int p, bool rev,
                      State *out, Census *result) {
    U i = blockDim.x * blockIdx.x + threadIdx.x;
    if ((i >> 5) >= n)
        return;
    auto task = jobs[i >> 5];
    if ((i & 31) >= task.n)
        return;
    const auto &a = left[task.left];
    const auto &b = right[task.first + (i & 31)];
    int len = p - TAIL, period = a.period;
    Byte digit[WIDTH];
    for (int j = 0; j < len; j++)
        digit[j] = a.q[j];
    for (int j = len; j < p; j++) {
        int v = b.q[j - len];
        if (v < digit[j - period])
            return;
        if (v != digit[j - period])
            period = j + 1;
        digit[j] = v;
    }
    if (p % period)
        return;
    int first = 0;
    if (rev)
        for (int j = 1; j < p; j++)
            if (digit[j] == digit[0]) {
                int u = j, v = first;
                for (int k = 0; k < p; k++) {
                    if (digit[u] != digit[v]) {
                        if (digit[u] < digit[v])
                            first = j;
                        break;
                    }
                    u = u ? u - 1 : p - 1;
                    v = v ? v - 1 : p - 1;
                }
            }
    int gain = 0;
    State row{};
    for (int j = 0; j < p; j++) {
        int q = digit[first];
        if (!(q & 1))
            row.even |= 1ull << j;
        first = rev ? (first ? first - 1 : p - 1) : (first + 1 < p ? first + 1 : 0);
        int next = digit[first], u;
        if (rev) {
            int high = next - q % 10;
            bool g = q >= 9 && high == 1;
            int offset = q - (g ? 10 : 1) * high;
            u = (g ? 4 + 2 * (offset + 1) : -2 * offset) + q / 10;
        } else {
            bool g = q >= 10 || (q == 9 && next == 10);
            u = g ? 4 + 2 * (q - 9) + (q >= 10) : 2 * (next - 2 * q);
        }
        gain += u >= 4;
        row.sym[rev ? p - 1 - j : j] = u;
    }
    atomicAdd(&result->byGain[gain], 1u);
    U z = atomicAdd(&result->total, 1u);
    out[z] = row;
}

struct Frontier : Scan<State> {
    using Scan<State>::Scan;
    vector<int> follow[19];
    Byte digit[WIDTH];
    map<int, Count> count;
    vector<Prefix> left;
    vector<Tail> right;
    vector<Job> jobs;
    U from[19][19]{}, to[19][19]{}, planned = 0;
    Device<Census> counters{1};
    Device<Tail> tailD{65536};
    Device<Prefix> prefixD{cap / 32};
    Device<Job> jobD{cap / 16};
    bool allowed[WIDTH + 1][19][19]{};
    void dispatch() {
        if (jobs.empty())
            return;
        prefixD.copy(left.data(), left.size());
        jobD.copy(jobs.data(), jobs.size());
        gpu(cudaMemset(counters.p, 0, sizeof(Census)));
        seeds<<<(jobs.size() + 3) / 4, 128>>>(prefixD.p, tailD.p, jobD.p, jobs.size(), p, reverse,
                                              a.p, counters.p);
        gpu(cudaGetLastError());
        Census batch;
        gpu(cudaMemcpy(&batch, counters.p, sizeof batch, cudaMemcpyDeviceToHost));
        U n = 0;
        for (int g = 0; g <= p; g++)
            if (batch.byGain[g]) {
                count[g] += batch.byGain[g];
                n += batch.byGain[g];
            }
        require(n == batch.total && n <= planned, "candidate count");
        selected += n;
        search(n);
        jobs.clear();
        left.clear();
        planned = 0;
    }
    void prefix(int period) {
        int x = digit[p - TAIL - 1], v = digit[0];
        U i = from[x][v], z = to[x][v], n = z - i;
        if (!n)
            return;
        if (planned + n > cap / 3 || left.size() + 1 > cap / 32 ||
            jobs.size() + (n + 31) / 32 > cap / 16)
            dispatch();
        require(n <= cap / 3 && (n + 31) / 32 <= cap / 16, "batch too small");
        planned += n;
        Prefix a{};
        a.period = period;
        copy_n(digit, p - TAIL, a.q);
        U id = left.size();
        left.push_back(a);
        for (; i < z; i += 32)
            jobs.push_back({id, i, min(32u, z - i)});
    }
    void finish(int i, int x, int b, Tail &row) {
        if (i == TAIL) {
            if (allowed[1][x][b])
                right.push_back(row);
            return;
        }
        for (int q : follow[x])
            if (q >= b && allowed[TAIL - i][q][b]) {
                row.q[i] = q;
                finish(i + 1, q, b, row);
            }
    }
    void list(int d, int period) {
        if (d == p - TAIL) {
            prefix(period);
            return;
        }
        int x = digit[d - 1];
        for (int y : follow[x])
            if (y >= digit[d - period] && allowed[p - d][y][digit[0]]) {
                digit[d] = y;
                list(d + 1, y == digit[d - period] ? period : d + 1);
            }
    }
    void run() {
        if (reverse) {
            for (int v = 1; v <= 18; v++)
                for (int q = 1; q <= 18; q++)
                    for (int h : {0, 1}) {
                        int carry = (q + h) / 10;
                        if (q >= 10 && h)
                            continue;
                        if (q % 10 + (carry ? 1 : q + h) == v)
                            follow[v].push_back(q);
                    }
        } else {
            for (int q = 1; q <= 18; q++) {
                if (q >= 10)
                    follow[q] = {q - 9};
                else if (q == 9)
                    follow[q] = {18, 10};
                else
                    follow[q] = {2 * q, 2 * q + 1};
            }
        }
        for (int b = 1; b <= 18; b++) {
            allowed[0][b][b] = true;
            for (int j = 1; j <= p; j++)
                for (int x = b; x <= 18; x++) {
                    for (int y : follow[x]) {
                        allowed[j][x][b] |= allowed[j - 1][y][b];
                    }
                }

            for (int x = b; x <= 18; x++) {
                from[x][b] = right.size();
                Tail t{};
                finish(0, x, b, t);
                to[x][b] = right.size();
            }
        }
        require(right.size() <= 65536, "tail count");
        tailD.copy(right.data(), right.size());
        for (int b = 1; b <= 18; b++) {
            // The two shortest alternating cycles have large descendant
            // sets at period 64. Give each starting sum its own batch.
            if (p == 64 && b >= 6)
                dispatch();
            digit[0] = b;
            list(1, 1);
        }
        dispatch();
        for (auto [g, n] : count)
            cout << "R " << g << " " << n << "\n";
        for (int i = 1; i <= height; i++)
            cout << "L " << i << " " << widths[i] << "\n";
        cout << "D " << p << " " << selected << " " << skipped << " " << height << " " << walked
             << " " << hits << endl;
        cerr << "time " << elapsed() << " " << walked << " " << maxwidth << endl;
    }
};
} // namespace
int main(int argc, char **argv) try {
    if (argc != 5)
        throw runtime_error("cuda_even PERIOD DEPTH REVERSE CAPACITY");
    int p = stoi(argv[1]), d = stoi(argv[2]), rev = stoi(argv[3]), cap = stoi(argv[4]);
    require(18 <= p && p <= 64 && 1 <= d && d <= 100000 && (rev == 0 || rev == 1) && cap >= 16384 &&
                cap < 100000000,
            "input");
    gpu(cudaSetDeviceFlags(cudaDeviceScheduleBlockingSync));
    gpu(cudaSetDevice(0));
    Frontier(p, d, rev, cap).run();
} catch (const exception &e) {
    cerr << e.what() << endl;
    return 1;
}
