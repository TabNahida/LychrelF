#pragma once
// Unfiltered final layer. All sums must close in time, without
// asking for another digit pair on the inside.
#ifdef REVERSE_SEGMENTS
void raw_step(const Schedule &s, Key x, vector<Key> &out) {
    for (int r = 0; r < 19; r++) {
        auto join = [&](auto &&self, int j, int t, Key y) -> void {
            if (j < 0) {
                if (t == r)
                    out.push_back(y);
                return;
            }
            const auto &table = segments[s.length[j]];
            const auto &row = table[(x >> s.pos[j]) & (table.size() - 1)];
            for (auto e : row.incoming[t])
                self(self, j - 1, e.before, y | (Key(e.output) << s.pos[j]));
        };
        join(join, growth - 1, r, 0);
    }
}
#else
void raw_step(const Pattern &pat, Word x, vector<Word> &out) {
    for (int q = 0; q < 19; q++) {
        auto fill = [&](auto &&self, int j, int t, Word y) -> void {
            if (j == pat.g) {
                if (q == t)
                    out.push_back(y);
                return;
            }
            const auto &a = pat.rules.tables[pat.span[j]][(x >> pat.shift[j]) & pat.mask[j]];
            for (auto e : a.from[t])
                self(self, j + 1, e.sum, y | (Word(e.code) << pat.shift[j]));
        };
        fill(fill, 0, q, 0);
    }
}
#endif
