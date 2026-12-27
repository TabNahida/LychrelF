"""The base-5954 family, its two entrances and the clock-independent gap."""
import json
import unittest

from scripts import deep_centers as centers, deep_starts as starts
from scripts.return_seeds import fingerprint, step


class DeepCenterTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.seeds = centers.read()
        cls.roots = starts.read()

    def test_family_and_entrances(self):
        stats = centers.verify(self.seeds)
        self.assertEqual((stats["bases"], stats["digits"]), (1, 6158))
        self.assertEqual(stats["entries"][0]["mismatch"], [0]*8)
        self.assertEqual(stats["disjoint_orbits"][0]["offset"], 94)
        starts.verify(self.roots)
        for i, x in enumerate(self.roots):
            self.assertLess(x[0], x[-1])
            self.assertGreater(x[0], 1)
            for _ in range(5):
                x = step(5954,x)
            self.assertEqual(x, starts.targets()[i])

    def test_both_gaps_and_returns(self):
        b = starts.BASE
        x, = self.seeds
        for k in (0, 1, 17, 80):
            v = [centers.pairs.insert(x,starts.AT,b-1,b,k+t) for t in range(3)]
            u = [v[0]]
            for _ in range(8):
                word = u[-1]
                self.assertNotEqual(word[0], word[-1])
                u.append(step(b,word))
            self.assertLess(len(u[3]),len(v[1]))
            self.assertLess(v[1],u[4])
            self.assertEqual(u[8],v[2])

    def test_corruption_and_exports(self):
        a, c = self.roots
        self.assertNotEqual(fingerprint(a),fingerprint(c))
        with self.assertRaises(ValueError):
            starts.verify([c,a])
        bad = a[:3000]+((a[3000]+1) % 5954,)+a[3001:]
        with self.assertRaises(ValueError):
            starts.verify([bad,c])
        data = json.loads(starts.LEAN.read_text())
        from hashlib import sha256
        self.assertEqual(data["sources"][starts.NAME],
                         sha256(starts.source(self.roots).encode()).hexdigest())
        self.assertEqual(data["proof"]["wrong_proof_rejected_by_both"], "DeepStarts.left")
        self.assertEqual(data["proof"]["kernel_replay"], ["leanchecker","nanoda_bin"])
