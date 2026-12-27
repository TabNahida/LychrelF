"""Direct checks on the mixed-center lower bounds."""
from itertools import product
import json
import unittest

from scripts import mixed_centers as mix


class MixedCenterTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.groups = mix.inputs()

    def test_table(self):
        saved = json.loads(mix.REPORT.read_text())
        self.assertEqual(saved, json.loads(json.dumps(mix.census())))
        rows = {x["base"]: x for x in saved["examples"]}
        self.assertEqual(rows[126]["counts"][1], 171022)
        self.assertEqual(rows[5954]["counts"][4], 495349473100)
        self.assertEqual(rows[17666]["counts"][-1], 56894)
        self.assertEqual(rows[5954]["marker"], 394)
        data = json.loads(mix.LEAN.read_text())
        self.assertEqual(data["kernel_replay"], ["leanchecker", "nanoda_bin"])

    def test_enumerate(self):
        # Count all small codes by cost, including repeated radii.
        radii = (1, 1, 2)
        counts = [0]*14
        stack = [0]
        while stack:
            cost = stack.pop()
            for r in radii:
                if cost+r < len(counts):
                    counts[cost+r] += 1
                    stack.append(cost+2*r+1)
            if cost+1 < len(counts):
                stack.append(cost+1)
        self.assertEqual(counts, [mix.count(radii, i) for i in range(14)])

    def test_markers_and_code(self):
        clock = mix.phases(self.groups[126])
        first = clock[0]
        with self.assertRaises(ValueError):
            mix.markers((first[0], first[0]))
        for code in ((0,), (None, 1), (1, 0), (0, 1, None, 0)):
            mix.trace(clock, code)
        for i in (0, 1):
            self.assertEqual(mix.encode(first, (i, None, i, i)), first[i].word((1, 0, 1)))
        words = {mix.encode(first, code) for code in product((0, 1), repeat=4)}
        self.assertEqual(len(words), 16)
        self.assertEqual({len(word) for word in words}, {182+6*127})

    def test_different_lengths(self):
        first = mix.phases(self.groups[5954])[0]
        a = mix.encode(first, (0, 2, 1))
        b = mix.encode(first, (2, 0, 1))
        self.assertEqual(len(a), len(b))
        self.assertNotEqual(a, b)
        with self.assertRaises(ValueError):
            mix.encode(first, (1, None))
