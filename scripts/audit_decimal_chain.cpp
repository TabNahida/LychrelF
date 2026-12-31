// Independent whole-digit replay of decimal_chain. An interior section is a
// literal decimal word made of two opposite intervals. Apply ordinary addition
// to entire words, losing one column through the first non-nine at each
// artificial edge. This never uses the generator's digit-sum update.
#include "decimal_add.hpp"
#include "decimal_seed.hpp"
#include <algorithm>
#include <fstream>
#include <iostream>
#include <stdexcept>
#include <string>
#include <vector>

namespace {
using namespace std;
using orbit_digits::Byte;
void check(bool ok, const char *why) {
    if (!ok)
        throw runtime_error(why);
}
int number(const string &s, int maximum) {
    size_t k = 0;
    int i = stoi(s, &k);
    check(k == s.size() && i > 0 && i <= maximum, "invalid number");
    return i;
}
struct Cut {
    int m, nines, sum, carry;
};
int get(ifstream &stream, int size) {
    unsigned z = 0;
    for (int i = 0; i < size; ++i) {
        int x = stream.get();
        check(x != EOF, "missing cut");
        z |= unsigned(x) << (8 * i);
    }
    check(z <= 100000000, "oversize cut");
    return int(z);
}

struct Replay {
    static constexpr int batch = 80, halo = 384, edge = 2048, chunk = 131072;
    Cut cut[batch];
    int growth[batch], mismatch[batch];
    decltype(orbit_digits::routine()) add;

    // At each depth, the low end is written first. The high end is
    // written last in reverse order. Centre sections have no internal cut.
    bool section(const Byte *source, Byte *out, int digits, int count, int a, int b, bool centre) {
        int start = a ? a - halo : 0;
        int n = centre ? digits - 2 * start : 2 * (b + halo - start);
        if (start < 0 || n <= 0 || n > digits - 2 * start)
            return false;
        thread_local vector<Byte> j, k;
        j.resize(n + count);
        k.resize(n + count);
        Byte *x = j.data(), *y = k.data();
        if (centre)
            copy_n(source + start, n, x);
        else {
            copy_n(source + start, n / 2, x);
            copy_n(source + digits - start - n / 2, n / 2, x + n / 2);
        }
        int l = 0, r = n / 2;
        for (int step = 0; step < count; ++step) {
            auto sum = [&](int i) { return x[i] + x[n - 1 - i]; };
            if (!a) {
                int i = 0;
                while (i < r && x[i] == x[n - 1 - i])
                    ++i;
                if (i == r)
                    return false;
                mismatch[step] = i;
            }
            if (centre) {
                auto c = cut[step];
                int m = c.m - start;
                if (m <= l || m > r)
                    return false;
                int s = m - 1;
                while (s >= l && sum(s) == 9)
                    --s;
                if (s < l || m - 1 - s != c.nines || sum(s) != c.sum)
                    return false;
                --s;
                while (s >= l && sum(s) == 9)
                    --s;
                if ((s < l && a) || (s >= l && sum(s) > 9) != c.carry)
                    return false;
            }
            // Non-nine sums reset the unknown incoming carry. The
            // resetting digit itself may differ and is discarded too.
            if (a) {
                while (l < r && sum(l) == 9)
                    ++l;
                if (++l > a - start)
                    return false;
            }
            if (!centre) {
                while (r > l && sum(r - 1) == 9)
                    --r;
                if (--r < b - start)
                    return false;
            }
            int carry = add(x, y, n);
            if (!a)
                growth[step] = carry;
            // Keep this section registered to the full word, even if
            // the artificial leading digit made a different carry.
            if (!carry && growth[step])
                y[n] = 0;
            n += growth[step];
            digits += growth[step];
            if (centre)
                r = n / 2;
            swap(x, y);
        }
        if (centre) {
            copy_n(x + (a - start), digits - 2 * a, out + a);
        } else {
            copy_n(x + (a - start), b - a, out + a);
            copy_n(x + n - (b - start), b - a, out + digits - b);
        }
        return true;
    }
    void rows(const Byte *x, Byte *y, int n, int size, int threads) {
        int low = n / 2;
        for (int i = 0; i < size; ++i)
            low = min(low, cut[i].m);
        if (threads && low >= edge + 8192 && n / 2 - low <= 2 * chunk &&
            section(x, y, n, size, 0, edge, false)) {
            int middle = (low - edge - 8192) / chunk;
            int failed = 0;
#pragma omp parallel for num_threads(threads) reduction(| : failed)
            for (int i = 0; i <= middle; ++i) {
                int a = edge + i * chunk;
                if (!section(x, y, n, size, a, a + chunk, i == middle))
                    failed = 1;
            }
            if (!failed)
                return;
        }
        check(section(x, y, n, size, 0, 0, true), "invalid cut or palindrome");
    }
    void run(const string &seed, int steps, ifstream &stream, int threads) {
        int n = int(seed.size());
        vector<Byte> x(n + steps), y(n + steps);
        for (int i = 0; i < n; ++i)
            x[i] = seed[n - 1 - i] - '0';
        vector<int> hist;
        string gains, marks;
        auto note = [&](int j) {
            check(j < 52, "mismatch too far inward");
            if (int(hist.size()) <= j)
                hist.resize(j + 1);
            marks += char((j < 26 ? 'A' : 'a' - 26) + j);
            ++hist[j];
        };
        for (int t = 0; t < steps; t += batch) {
            int size = min(batch, steps - t);
            for (int i = 0; i < size; ++i)
                cut[i] = {get(stream, 4), get(stream, 2), get(stream, 1), get(stream, 1)};
            rows(x.data(), y.data(), n, size, threads);
            x.swap(y);
            for (int i = 0; i < size; ++i) {
                n += growth[i];
                gains += char('0' + growth[i]);
                note(mismatch[i]);
            }
        }
        check(stream.peek() == EOF && stream.eof() && !stream.bad(), "trailing data or I/O error");
        int d = 0;
        while (d < n / 2 && x[d] == x[n - 1 - d])
            ++d;
        check(d < n / 2, "palindromic endpoint");
        note(d);
        cout << "growth " << gains << "\nhits\nmismatch";
        for (int v : hist)
            cout << ' ' << v;
        cout << "\nfirst " << marks << "\nlast ";
        for (int i = n; i-- > 0;)
            cout.put(char('0' + x[i]));
        cout << endl;
        check(bool(cout), "write error");
    }
};
} // namespace

int main(int argc, char **argv) try {
    check(argc == 4, "expected STEPS CUTS THREADS");
    string seed = orbit_digits::read_seed("-");
    check(!seed.empty() && seed.front() != '0' && seed.size() <= 100000000 &&
              seed.find_first_not_of("0123456789") == string::npos,
          "invalid reference");
    ifstream stream(argv[2], ios::binary);
    check(bool(stream), "cannot open cut file");
    Replay job;
    job.add = orbit_digits::routine();
    job.run(seed, number(argv[1], 100000000), stream, number(argv[3], 32));
} catch (const exception &e) {
    cerr << e.what() << endl;
    return 1;
}
