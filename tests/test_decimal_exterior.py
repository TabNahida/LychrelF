"""Independent checks of the 52-step table and its finite-width boundary."""
from collections import Counter
from hashlib import sha256
import json
import unittest

from scripts import decimal_exterior as d


def cycles(period):
    """All time-labelled paths first, then quotient by rotation."""
    words = {}

    def walk(path, s):
        q = path[-1]
        if len(s) == period:
            if path[0] == q:
                word = path[:-1]
                key = min(word[i:]+word[:i] for i in range(period))
                words[key] = s
            return
        for c in (0, 1):
            v = str(q+c)
            total = int(v[0])+q % 10
            walk(path+(total,), s+str(len(v)-1))

    for start in range(1, 19):
        walk((start,), "")
    return words


class DecimalExterior(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.report = json.loads(d.REPORT.read_text())
        cls.rows = cls.report["records"]
        cls.groups = {}
        group = []
        for line in d.DATA.read_text().splitlines():
            group.append(line)
            if line.startswith("D "):
                cls.groups[int(line.split()[1])] = group
                group = []
        if group:
            raise ValueError("unfinished period")

    def test_rotations(self):
        for p in range(1, 14):
            roots = cycles(p)
            self.assertEqual(d.necklaces(p), Counter(s.count("1") for s in roots.values()))
            self.assertEqual(sum(d.excluded(p, s) for s in roots.values()),
                             sum(d.excluded_count(p, s) for s in d.OMIT.get(p, ())))

    def test_equations(self):
        for u in range(26):
            self.assertEqual(d.pack(*d.letter(u)), u)
        for p in range(2, 18):
            for s, w in d.parse(self.groups[p], p)[0]:
                bits = d.paired.modes(s)
                xs = d.paired.exterior_steps(10, bits, d.decimal_depth.unpack(s, w))
                expected = [bytes(d.pack(mode, *z) for mode, z in zip(bits, x)) for x in xs]
                got = []
                d.rows(d.encode(s, w), True, got.append)
                self.assertCountEqual(expected, got)

    def test_short_center(self):
        self.assertEqual(set(d.forbidden()), {bytes([a, b]) for a, b in
                                             [(25, 0), (25, 1), (4, 2), (4, 3)]})
        for a in range(26):
            for b in range(26):
                step = bytes([a, b])
                if d.short_center(step):
                    self.assertTrue(d.possible(step) >> 19)
        # Two digits project to their sum, so the converse may fail.
        self.assertTrue(d.possible((5, 2)) >> 19)
        self.assertFalse(d.short_center((5, 2)))
        with self.assertRaisesRegex(ValueError, "realizable center"):
            d.audit([("01", "ac")], False)

    def test_report(self):
        self.assertEqual(list(self.groups), list(range(2, 53)))
        self.assertEqual(self.report["data_sha256"], sha256(d.DATA.read_bytes()).hexdigest())
        self.assertEqual(self.report["start_sha256"], sha256(d.SEEDS.read_bytes()).hexdigest())
        self.assertEqual([sum(r[k] for r in self.rows) for k in
                          ("outer_cycles", "omitted", "retained", "paths", "children",
                           "phases", "distinct", "centers")],
                         [989015325, 20, 22187371350, 1786, 40212, 1842, 899, 101510])
        for row, (p, group) in zip(self.rows, self.groups.items(), strict=True):
            cuts, info = d.parse(group, p)
            self.assertEqual(row["steps"], p)
            self.assertEqual(row["maximum"], d.MAXIMUM[p])
            if p in (2, 19, 34, 35, 52):
                info.update(d.audit(cuts, p in d.EXTRA))
            self.assertEqual(row | info, row)

    def test_orbits(self):
        self.assertEqual(max(d.MAXIMUM[p] for p in range(2, 8)), 8)
        for row, (p, x, y, w) in zip(self.rows, d.examples(), strict=True):
            self.assertEqual([row[k] for k in ("steps", "initial", "final", "gains", "next_pair")],
                             [p, len(x), len(y), w.pattern, w.first_difference])
            self.assertEqual((x[:w.width], x[-w.width:]), (y[:w.width], y[-w.width:]))
            if p < 15:
                # Discard separation of ends and test all available depths.
                z = x
                for _ in range(p):
                    z = str(int(z)+int(z[::-1]))
                self.assertEqual(y, z)
                self.assertEqual(next(i for i in range(len(x)) if
                                      int(x[i])+int(x[-1-i]) != int(y[i])+int(y[-1-i])), w.width)

    def test_tampering(self):
        lines = self.groups[2]
        for bad in [lines[:-1], lines[:1]+lines, lines[:-1]+[lines[-1]+"1"]]:
            with self.assertRaises(ValueError):
                d.parse(bad, 2)
        with self.assertRaises(ValueError):
            d.encode("10", "ae")
        group = self.groups[8].copy()
        group[0] = "F 10101010 aaaaaaaa"
        with self.assertRaisesRegex(ValueError, "growth word"):
            d.parse(group, 8)

    def test_lean(self):
        proof = json.loads(d.REPORT.with_name("decimal_exterior_lean.json").read_text())
        self.assertEqual(len(proof["theorems"]), 157)
        self.assertEqual(sum(x.endswith(".nonpalindrome") for x in proof["theorems"]), 51)
        self.assertIn("ExteriorOrbit.literal", proof["theorems"])
        for f, h in proof["inputs"].items():
            self.assertEqual(sha256((d.ROOT/f).read_bytes()).hexdigest(), h)


if __name__ == "__main__":
    unittest.main()
