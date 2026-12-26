"""Direct arithmetic checks for the two disjoint pairs."""
import json
import math
import unittest

from scripts import eight_examples as ex
from tests.test_short_cycles import advance


class EightExampleTests(unittest.TestCase):
    def test_four_lean_inputs(self):
        r = ex.verify(ex.read())
        self.assertEqual((r["bases"], r["odd_bases"], r["digits"]), (2, 2, 7010))
        self.assertEqual([v["length"] for v in r["entries"]], [2646, 2646, 859, 859])
        proof = json.loads(ex.LEAN.read_text())
        digest = ex.pairs.replay.digest
        self.assertEqual(proof["digit_index_sha256"], digest(ex.REPORT))
        for path, value in proof["inputs"].items():
            self.assertEqual(digest(ex.ROOT / path), value)
        self.assertEqual(proof["proof"]["kernel_replay"], ["leanchecker", "nanoda_bin"])
        self.assertIn(proof["proof"]["wrong_proof_rejected_by_both"], proof["theorems"])
        self.assertEqual(len(proof["theorems"]), 4)

    def test_disjoint_starts(self):
        seeds = ex.read()
        for i, gap in ((0, 3), (2, 140)):
            b = ex.JOBS[i][0]
            for k in (0, 4, 63):
                pair = []
                for j in (i, i+1):
                    _, _, c, _, w, _ = ex.JOBS[j]
                    a = int(c[-1])*(b-1)
                    pair.append(ex.pairs.insert(seeds[j], w, a, b, k))
                for step in range(8):
                    x, y = pair
                    first = next(a+1 for a in range(w)
                                 if x[a] != y[a] or x[-a-1] != y[-a-1])
                    self.assertEqual(first, gap)
                    pair = [advance(b, v) for v in pair]
                    self.assertEqual([len(v)-len(x) for v in pair], [int(step % 4 == 0)]*2)
                for j, u in enumerate(pair, i):
                    a = int(ex.JOBS[j][2][-1])*(b-1)
                    self.assertEqual(u, ex.pairs.insert(seeds[j], w, a, b, k+1))

    def test_switch_counts(self):
        rows = ex.verify(ex.read())["twins"]
        for length, totals in ((3000, (2482, 109972)), (4000, (38941675584392, 38034892))):
            for family, total in zip(rows, totals, strict=True):
                count = 0
                for t in family["switches"]:
                    k, m = (length-t["initial_width"])//2, t["switch"]
                    count += sum(math.comb(k-j*(m-1), j) for j in range(k//m+1))
                self.assertEqual(count, total)

    def test_reject_modified_center(self):
        x, y = ex.read()[:2]
        q = len(y)//2
        y = y[:q]+((y[q]+1) % 1045,)+y[q+1:]
        with self.assertRaisesRegex(ValueError, "centers"):
            ex.twins(0, [x, y])
