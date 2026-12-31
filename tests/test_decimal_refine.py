"""Small examples checked by direct addition, with and without truncation."""
from array import array
from itertools import product
import json
import random
import subprocess
import unittest

from scripts import decimal_refine as r

u = r.u


def word(text):
    return bytes(u.DIGITS.index(x) for x in text)


def with_centre(q, centre):
    s = u.c.representative(q)
    return s[:len(q)]+centre+s[len(q):]


class PrefixTests(unittest.TestCase):
    def test_concrete_carries(self):
        for text in ["99", "A9", "987", "9199", "FI69", "37801", "163GI", "HH668I6"]:
            q = word(text)
            m = len(q)
            possible = set(u.streams({q: (0, 0)}, m))
            for centre in ("", "0", "4", "5", "9", "19", "9999"):
                x = with_centre(q, centre)
                y = str(int(x)+int(x[::-1]))
                growth = len(y)-len(x)
                self.assertIn((u.c.opposite(y.encode(), m), growth,
                               y[:m] == y[-m:][::-1], growth, growth), possible)

    def test_density_trie(self):
        # The root has 18 sons. The second child branches once more.
        tree = bytes([255, 4, 255, 5, 255]+list(range(19))+[6]*17+[7]*16)
        self.assertEqual(u.density_prices(tree, [word("1"), word("2")]), 18)
        self.assertEqual(u.density_prices(tree, [word("2I"), word("20")]), 6)
        self.assertEqual(u.density_prices(tree, [word("210"), word("21C"), word("III")]), 12)
        self.assertEqual(u.density_prices(tree, [word("20"), word("II")]), 7)
        with self.assertRaises(ValueError):
            u.density_prices(tree, [word("2"), word("12")])

    def test_narrow_example(self):
        seed = word("HH668I6")
        first, refined = r.replay(seed, 20, 10, 3)
        self.assertEqual([(i, t[2]) for i, t in enumerate(first, 1) if t[2]], [(18, 1)])
        self.assertEqual(len(refined), 18)
        self.assertFalse(any(v[2] or v[3] or v[4] for v in refined))
        for centre in [""]+[str(i).zfill(2) for i in range(100)]:
            s = with_centre(seed, centre)
            for _ in range(20):
                s = str(int(s)+int(s[::-1]))
                self.assertNotEqual(s, s[::-1])

    def test_keep_real_hits(self):
        # A hit can have an outgoing arc to a later hit.
        both = [r.Layer(1, array("I", [3, 2])), r.Layer(1, array("I", [1, 0]))]
        self.assertEqual(r.backward(both), [[1, 1, 1, 1, 2], [1, 1, 1, 1, 0]])
        # Before the very first hit of each integer, the relaxation must
        # include that event, even when projections are repeatedly shortened.
        tested = 0
        for a, b in product(range(1, 10), range(10)):
            s = str(1001*a+10*b)
            q = u.c.opposite(s.encode(), 2)
            for j in range(15):
                s = str(int(s)+int(s[::-1]))
                if s == s[::-1]:
                    tested += 1
                    for g in r.replay(q, j+1, 32, 3):
                        self.assertTrue(g[j][2] and g[0][3])
                    break
        self.assertGreater(tested, 30)

    def test_projection(self):
        edges = array("I", [0, 1, 3, 4, 7])
        out, m = r.project({b"ab": (1, 2), b"ac": (2, 2), b"bb": (3, 3)}, edges, 2, 1, 2)
        self.assertEqual((m, out, list(edges)), (1, {b"a": (1, 2), b"b": (2, 3)}, [0, 1, 3, 2, 5]))
        with self.assertRaisesRegex(ValueError, "ambiguous"):
            r.project({b"ab": (1, 2), b"ac": (2, 3)}, array("I"), 2, 1, 1)
        with self.assertRaisesRegex(ValueError, "budget"):
            r.project({b"ab": (1, 2), b"ac": (2, 2)}, array("I"), 2, 2, 1)

    def test_sufficient_depth(self):
        for x in [1, 9, 19, 57, 89, 196, 9009, 10000, 12090]:
            n = 12
            s = str(x)
            fee = 4 if x == 196 else 6
            d = len(s)+3+(3*(n-1)+fee)//5
            q = bytes(int(a)+int(b) for a, b in zip(s, s[::-1]))
            seed = q+bytes(d-len(q))
            actual, doubled = s, s+"0"*(2*(d-len(s)))+s
            self.assertEqual(u.c.opposite(doubled.encode(), d), seed)
            states = {seed: (0, 0)}
            for _ in range(n):
                actual = str(int(actual)+int(actual[::-1]))
                doubled = str(int(doubled)+int(doubled[::-1]))
                layer = list(u.streams(states, d))
                self.assertEqual(any(r[2] for r in layer), actual == actual[::-1])
                self.assertEqual(doubled == doubled[::-1], actual == actual[::-1])
                states = {q: (0, 0) for q, *_ in layer}

    def test_short_cut_can_overpredict(self):
        states, marks = {word("7I7"): (0, 0)}, []
        for j in range(1, 13):
            layer = list(u.streams(states, 3))
            if any(r[2] for r in layer):
                marks.append(j)
            states = {q: (0, 0) for q, *_ in layer}
        self.assertEqual(marks, [6, 10, 12])

    def test_reports(self):
        a, b, c = [json.loads(f.read_text()) for f in (u.c.REPORT, u.REPORT, r.REPORT)]
        self.assertEqual(b["start_sha256"], a["final_ends_sha256"])
        self.assertEqual(b["start"], a["through"])
        self.assertEqual(b["start_digits"], a["digits"])
        self.assertEqual(b["first_steps"]+a["through"], b["checkpoint"])
        self.assertEqual(b["checkpoint_digits"], b["start_digits"]+b["first_gains"])
        self.assertEqual(b["checkpoint"], c["checkpoint"])
        self.assertEqual(b["sums"], c["sums"])
        self.assertEqual(b["segment"][1], len(c["sums"]))
        self.assertEqual(u.c.split_counts(word(b["sums"])), b["split_exponents"])
        self.assertEqual(b["archive"], u.db.digest(u.ARCHIVE))
        self.assertEqual(b["through"], b["checkpoint"]+b["clear"])
        self.assertEqual(b["first_possible"], len(b["tentative_inputs"]))
        self.assertEqual(b["exact_through"]+1, b["first_ambiguous_gain"])
        self.assertEqual(b["joint_saving"], b["through"]-2*(b["checkpoint_digits"]-3)
                         - b["endpoint"]["joint_with_twice_gains"])
        self.assertEqual(b["frequency_intercept"], 23*b["endpoint"]["frequency"]+22)
        self.assertEqual(c["through"], b["checkpoint"]+r.STEPS)
        self.assertEqual(c["guaranteed_steps"], r.STEPS)
        self.assertEqual(c["budget"], r.CAP)
        self.assertEqual(len(c["passes"]), r.PASSES)
        self.assertEqual(c["passes"][0]["marks"][0], [b["clear"]+1, b["first_possible"]])
        self.assertEqual(sum(p["vertices"] for p in c["passes"]), 165891328)
        self.assertEqual(c["passes"][-1]["marks"], [])
        self.assertEqual(c["passes"][-1]["live"], 0)

    def test_kernel_inputs(self):
        a = json.loads(r.PROOF.read_text())
        self.assertEqual(a["wrong_proof_rejected_by_both"], r.KEYS[0])
        self.assertEqual(a["inputs"], {"formal/"+m+".lean":
                         u.db.digest(r.ROOT/"formal"/(m+".lean"))["sha256"] for m in r.MODULES})
        self.assertEqual([s.split()[1] for s in a["statements"] if s.startswith("theorem ")],
                         r.KEYS)

    def test_boundary(self):
        record = json.loads(u.c.REPORT.read_text())
        self.assertEqual(len(u.start(record)), 2*record["remaining"])
        self.assertEqual(u.c.split_counts(word("CH")), {"2": 1, "7": 1})


@unittest.skipUnless(u.ENGINE.is_file() and r.ENGINE.is_file(), "build decimal_tail and decimal_refine")
class PrefixNativeTests(unittest.TestCase):
    def test_controls(self):
        u.controls()
        rng = random.Random(7251)
        for seed, k in [(word("HH668I6"), 10), (word("9"), 32), (word("313"), 128)] + [
            (bytes([rng.randrange(1, 19)]+[rng.randrange(19) for _ in range(j)]), 128)
            for j in range(1, 25)]:
            self.assertEqual(u.native(seed, k, 20), u.replay(seed, k, 20))
            self.assertEqual(r.run(seed, 20, k, 3), r.replay(seed, 20, k, 3))

    def test_invalid(self):
        for cmd in ([r.ENGINE, "20", "6", "2"], [u.ENGINE, "80", "20"]):
            for text in ("?", "J", "099", "91 32", ""):
                with self.assertRaises(subprocess.CalledProcessError):
                    subprocess.run(cmd, input=text, text=True, capture_output=True, check=True)


if __name__ == "__main__":
    unittest.main()
