// Forward count of decimal end matches.
#define main one_run_driver
#include "one_run_frontiers.cpp"
#undef main
#include "decimal_depth.hpp"

namespace {
using namespace depth_test;
#include "decimal_raw.hpp"

void solve(Job &job, const Rules &r) {
    Endpoints endpoints(10, job.steps, job.gain);
    for (auto mask : endpoints.masks) {
        string bits = word(mask, job.steps);
        Pattern pat(r, bits);
        pat.rotation = 0;
        Worker root(pat);
        root.expand(0, true);
        job.scan(bits, root.out,
                 [&](const vector<Word> &row, U first, U stop, vector<Word> &buffer, bool raw) {
                     Worker step(pat);
                     step.out.swap(buffer);
                     for (U i = first; i < stop; ++i) {
                         if (raw)
                             raw_step(pat, row[i], step.out);
                         else
                             step.expand(row[i]);
                     }
                     step.out.swap(buffer);
                 });
    }
}
} // namespace
int main() try {
    Rules r(10);
    for (;;) {
        depth_test::Job job;
        if (!job.read(8 * sizeof(Word)))
            break;
        solve(job, r);
        job.finish();
    }
    return 0;
} catch (const std::exception &e) {
    std::cerr << e.what() << '\n';
    return 1;
}
