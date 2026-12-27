"""Test the native symbolic proof against the unfiltered and ordinary carry calculations."""
import json
import subprocess
import unittest

from scripts import slow_rings as rings

ENGINE = rings.ROOT/"build/native/slow_rings"


class RingTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.states = rings.templates()
        cls.saved = json.loads(rings.REPORT.read_text())

    def test_layers(self):
        layers = self.saved["layers"]
        self.assertEqual(list(map(len, layers)), [14, 15, 15, 18, 19, 19])
        self.assertTrue(all(r[-1] == [0, 0, 0] for r in layers))
        self.assertEqual(max(v for r in layers for v, _, _ in r), 4385421)
        self.assertEqual(max(e for r in layers for _, e, _ in r), 14618828)
        self.assertEqual(rings.report(self.states, layers), self.saved)

    def test_proof(self):
        proof = json.loads(rings.LEAN.read_text())
        self.assertEqual(proof["kernel_replay"], ["leanchecker", "nanoda_bin"])
        self.assertEqual(proof["wrong_proof_rejected_by_both"], "Slow.Test.primitive")
        for key in rings.KEYS:
            self.assertTrue(any(line.startswith("theorem "+key+" ") for line in proof["statements"]), key)

    def test_twist(self):
        self.assertEqual(rings.twist([(0, 0, 1, 0), (1, 0, 1, 1)]),
                         ((0, 0, 1, 1), (1, 0, 1, 0)))
        row = [(0, 0, 1, 0, 1, 1), (1, 1, 1, 1, 1, 0), (0, 0, 0, 1, 0, 0)]
        self.assertEqual(rings.twist(row),
                         ((0, 1, 1, 0, 1, 0), (1, 0, 1, 1, 0, 0), (0, 0, 0, 1, 1, 1)))
        for t in ("", "3 1 0 0 0", "2 2 0 0 0", "2 1 1 1 0", "2 1 3 5 1",
                  "2 1 0 0 0\n2 2 0 0 0"):
            with self.assertRaises(ValueError):
                rings.parse(t, 2)

    @unittest.skipUnless(ENGINE.is_file(), "build slow_rings with xmake")
    def test_native(self):
        for h in (2, 3, 4):
            rows = rings.native(ENGINE, self.states, h)
            self.assertEqual(rows, self.saved["layers"][h-2])
            self.assertEqual(len(rings.native(ENGINE, self.states, h, False)), len(rows))
        data = rings.states_text(self.states)
        for head in ("0 0", "8 1", "2 2"):
            self.assertNotEqual(subprocess.run([ENGINE], text=True, input=head+"\n"+data,
                                               capture_output=True).returncode, 0)
        for bad in (self.states[:-1], [self.states[0]]*44):
            with self.assertRaises(subprocess.CalledProcessError):
                subprocess.check_output([ENGINE], text=True, input="3 0\n"+rings.states_text(bad),
                                        stderr=subprocess.PIPE)


if __name__ == "__main__":
    unittest.main()
