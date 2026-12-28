"""Independent arithmetic and graph checks on decimal growth phases."""
from hashlib import sha256
from itertools import product
import json
import unittest

from scripts import decimal_phase as d


def padded(x, k=3):
    s = str(x)
    return tuple(int(a)+int(b) for a, b in zip(s.ljust(k, "0")[:k], s[::-1].ljust(k, "0")[:k]))


class DecimalPhase(unittest.TestCase):
    def test_tables(self):
        code, report = d.generate()
        report["switches"] = d.check_switch()
        self.assertEqual(code, d.TBL.read_text())
        self.assertEqual(report, json.loads(d.REPORT.read_text()))
        self.assertEqual([r["counts"][-1] for r in report["layers"]], [19, 51, 173])
        self.assertEqual([r["edges"] for r in report["layers"]], [247, 358, 1144])
        self.assertEqual(report["aliases"], [[1, 5, 2, 13], [1, 6, 2, 13],
                                            [10, 4, 5, 12], [10, 5, 5, 12]])
        proof = json.loads(d.PROOF.read_text())
        self.assertEqual(proof["theorems"], d.KEYS)
        self.assertEqual(proof["wrong_proof_rejected_by_both"], d.KEYS[0])
        for name, expected in proof["inputs"].items():
            self.assertEqual(sha256((d.ROOT/name).read_bytes()).hexdigest(), expected)

    def test_carries(self):
        # Include one- and two-digit words and ends with overlaps.
        for x in range(1, 10001):
            y = x+int(str(x)[::-1])
            for k in range(1, 4):
                q = padded(x, k)
                self.assertIn((len(str(y))-len(str(x)), padded(y, k)),
                              [d.column(q, bit) for bit in range(2)])

    def test_all_three_at_once(self):
        # Work on the full graph, independently of the hierarchical trimming.
        # This uses arithmetic on fixed-width blocks for the transitions.
        words = {}
        for q in product(range(1, 19), range(19), range(19)):
            h = sum(v*10**(2-i) for i, v in enumerate(q))
            l = sum(v*10**i for i, v in enumerate(q))
            choices = []
            for bit in (0, 1):
                hi, lo = str(h+bit)[:3], str(l % 1000).zfill(3)[::-1]
                step = (int(h+bit >= 1000), *(int(a)+int(b) for a, b in zip(hi, lo)))
                choices.append(step)
            words[q] = choices
        remaining = {(i, *q) for i in range(17) for q in words}
        rows = {v: [(d.TURN[v[0]], *t[1:]) for t in words[v[1:]] if t[0] == d.RISE[v[0]]]
                for v in remaining}
        while True:
            left, right = set(), set()
            for v in remaining:
                for t in rows[v]:
                    if t in remaining:
                        left.add(v)
                        right.add(t)
            if left == right == remaining:
                break
            remaining = left & right
        _, stats = d.generate()
        self.assertEqual(sorted(remaining), list(map(tuple, stats["triples"])))
        self.assertEqual(len({t[1:] for t in remaining}), len(remaining))
        cycle = list(map(tuple, stats["alternating"]))
        for v, w in zip(cycle, cycle[1:]+cycle[:1]):
            self.assertEqual(set(rows[v]) & remaining, {w})

    def test_phase_and_sharpness(self):
        at = 0
        for s in d.PATTERNS:
            for r in range(len(s)):
                i = at+r
                for ch in s[r:]+s[:r]:
                    self.assertEqual(d.RISE[i], int(ch))
                    i = d.TURN[i]
                self.assertEqual(i, at+r)
            at += len(s)
        for a, b, c in d.check_switch():
            self.assertEqual(padded(int(a), 2), padded(int(b), 2))
            self.assertEqual(padded(int(b), 2), padded(int(c), 2))


if __name__ == "__main__":
    unittest.main()
