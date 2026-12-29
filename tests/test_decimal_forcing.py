from hashlib import sha256
import json
import unittest

from scripts import decimal_forcing as force


class DecimalForcing(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.report = json.loads(force.REPORT.read_text())

    def test_endpoint_sharpness(self):
        for which, (n, k) in force.LIMITS.items():
            if which == "rise":
                continue
            proof = force.lower(which)
            self.assertEqual(proof, self.report["lower"][which])
            self.assertEqual(len(proof["low"]), n-1)
            self.assertEqual(len(proof["start"]), k)
            self.assertNotEqual(proof["end"][0], 9)
        self.assertEqual(len(force.lower("high13")["high"]), 119)
        self.assertEqual(len(force.lower("high7")["high"]), 30)
        with self.assertRaises(ValueError):
            force.play((9,)*7, 0, 1)

    def test_allowed_words(self):
        self.assertEqual(force.check_links(), self.report["transitions"])
        for i in range(371):
            a = force.readings("mixed", i)
            b = force.readings("rise", i)
            self.assertEqual(len(a), 1+(i % 53 == 45))
            self.assertTrue(set(b) <= set(a))
            self.assertEqual(len(b), 1+(i % 53 == 45 and i//53 not in (2, 3)))
        self.assertEqual(force.readings("rise", 151), [1])
        self.assertEqual(force.readings("rise", 204), [0])

    def test_long_examples(self):
        # Join short blocks with several changes of direction, then test a
        # single switch at thirteen columns. The entire input stream is replayed.
        for rows, stages in ((force.TWELVE, [0, 1, 1, 0, 0, 1, 0]),
                             (force.THIRTEEN, [1, 1, 1, 2, 0, 0, 0])):
            links = {(i, j): v for pool, i, j, v in force.LINKS if pool == rows}
            mask, low, high = 0, "", ""
            for s, t in zip(stages, stages[1:]):
                mask = (mask << 53)+links[s, t]
                low += force.digits(force.LOW[s == 1])
                high += force.digits(force.HIGH[s == 1], 32)
            self.assertEqual(force.play(rows[stages[0]], mask, len(low)),
                             (rows[stages[-1]], low, high))

    def test_small_exclusions(self):
        lines = force.WINDOWS.read_text().splitlines()
        self.assertEqual([line.split()[0] for line in lines], list(force.LIMITS))
        for line in lines[:2]:
            name, *data = line.split()
            values = list(map(int, data))
            self.assertEqual(force.upper(name, values), self.report["upper"][name])
            values[2] = -1
            with self.assertRaises(ValueError):
                force.upper(name, values)
        lengths = {q: len(force.possible_high(q, 199)) for q in range(19) if q != 9}
        self.assertEqual({q for q in lengths if lengths[q] >= 113}, {7, 8})
        self.assertEqual(sorted(lengths.items()), list(map(tuple, self.report["lengths"])))

    def test_lean(self):
        proof = json.loads(force.LEAN.read_text())
        self.assertEqual(proof["kernel_replay"], ["leanchecker", "nanoda_bin"])
        self.assertEqual(proof["wrong_proof_rejected_by_both"], force.KEYS[0])
        self.assertTrue(all(any(s.startswith("theorem "+key+" ") for s in proof["statements"])
                            for key in force.KEYS))
        self.assertEqual({s.split()[1].split(".{")[0] for s in proof["statements"]
                          if s.startswith("axiom ")}, {"propext", "Quot.sound"})
        for path, value in proof["inputs"].items():
            self.assertEqual(sha256((force.ROOT/path).read_bytes()).hexdigest(), value)


if __name__ == "__main__":
    unittest.main()
