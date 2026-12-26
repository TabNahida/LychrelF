// Enumerate actual outer digits and solve temporal segments in reverse.
#define main audit_one_run_driver
#include "audit_one_run_frontiers.cpp"
#undef main
#include "decimal_depth.hpp"

namespace {
using namespace depth_test;
#define REVERSE_SEGMENTS
#include "decimal_raw.hpp"
#undef REVERSE_SEGMENTS
void solve(Job &job) {
    period = job.steps;
    growth = job.gain;
    Roots roots;
    roots.find();
    for (auto &[mask, row] : roots.groups) {
        Schedule s(mask);
        s.turn = 0;
        job.scan(word(mask, period), row,
                 [&](const vector<Key> &v, U first, U stop, vector<Key> &buffer, bool raw) {
                     Cursor c;
                     c.next.swap(buffer);
                     for (U i = first; i < stop; i++) {
                         if (raw)
                             raw_step(s, v[i], c.next);
                         else
                             c.expand(v[i], s);
                     }
                     c.next.swap(buffer);
                 });
    }
}
} // namespace
int main() try {
    prepare(10);
    for (;;) {
        depth_test::Job job;
        if (!job.read(8 * sizeof(Key)))
            break;
        solve(job);
        job.finish();
    }
    return 0;
} catch (const std::exception &e) {
    std::cerr << e.what() << '\n';
    return 1;
}
