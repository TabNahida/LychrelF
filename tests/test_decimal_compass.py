"""Three sums, nine short growth patterns and the 80-addition window."""
from copy import deepcopy
import json
import unittest

from scripts import decimal_compass as c


class CompassTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.data = c.make()

    def test_labels(self):
        pos, nxt = c.positions()
        self.assertEqual(len(pos), 79)
        self.assertEqual(sorted(nxt), list(range(79)))
        for i, (w, t) in enumerate(pos):
            self.assertEqual(pos[nxt[i]], (w, (t+1)%len(w)))
            self.assertTrue(c.periods.canonical(w))
        states, edges, _, _, lookup, _, m = self.data
        self.assertEqual((len(states), len(lookup), m), (815, 360, 18))
        self.assertEqual(set(lookup.values()), set(range(79)))
        self.assertEqual(max(map(len, edges)), 2)
        self.assertEqual(c.independent(self.data), 23825)

    def test_damage(self):
        for bad in range(4):
            table = deepcopy(self.data)
            states, _, bounds, cells, lookup, _, _ = table
            if bad == 0:
                bounds[0] = (0, 81)
            elif bad == 1:
                cells[17] = (18, 18, None)
            elif bad == 2:
                states[0] = states[1]
            else:
                lookup.popitem()
            with self.assertRaises(ValueError):
                c.independent(table)
        h = c.Heights()
        h.constrain(0, 0, 1)
        with self.assertRaises(ValueError):
            h.solve(set())

    def test_examples(self):
        pairs = [c.literal(x, i, 80, self.data)["at_18"] for i, x in c.EXAMPLES]
        self.assertEqual(pairs, [[2, "1046674074222471366650", [1, 5, 10]],
                                 [38, "1050779806757597978050", [1, 5, 5]]])
        with self.assertRaises(ValueError):
            c.literal(c.EXAMPLES[0][1], 31, 80, self.data)

    def test_reports(self):
        self.assertEqual(c.table(self.data), c.SOURCE.read_text())
        self.assertEqual(c.report(self.data), json.loads(c.REPORT.read_text()))
        proof = json.loads(c.PROOF.read_text())
        self.assertEqual(proof["wrong_proof_rejected_by_both"], c.KEYS[0])
        self.assertEqual(proof["kernel_replay"], ["leanchecker", "nanoda_bin"])
        for name in c.KEYS:
            self.assertIn("theorem "+name+" ", " ".join(proof["statements"]))


if __name__ == "__main__":
    unittest.main()
