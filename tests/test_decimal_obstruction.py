import json
import unittest
from hashlib import sha256
from itertools import product
from unittest import skipUnless

from scripts import decimal_obstruction as s


def masks(width):
    # Do each addition with ordinary integers including the chosen low carry.
    size = 10**width
    bits = [0]*size
    for x in range(size):
        base = x+int(f"{x:0{width}}"[::-1])
        for c in range(2):
            h, y = divmod(base+c, size)
            bits[y] |= 1 << (2*h+c)
    return bits


class DecimalObstructionTest(unittest.TestCase):
    def test_small(self):
        self.assertEqual(s.scan(""), 9)
        smaller = [9]
        for r in range(1, 6):
            ref = masks(r)
            expected = [m == 0 and smaller[x % len(smaller)] == 0 for x, m in enumerate(ref)]
            for x, bit in enumerate(ref):
                v = f"{x:0{r}}"
                self.assertEqual(s.scan(v), bit)
                self.assertEqual(s.blocks(v), expected[x])
                if expected[x]:
                    self.assertNotEqual(v, v[::-1])
            self.assertEqual(s.support(r), sum(map(bool, ref)))
            self.assertEqual(sum(expected), [0, 0, 512, 6664, 88538][r-1])
            smaller = ref

    def test_shifted(self):
        self.assertFalse(s.scan("9000"))
        self.assertTrue(s.scan("000"))
        self.assertFalse(s.blocks("9000"))
        x = 919000002
        self.assertEqual(str(x+int(str(x)[::-1])), "1119000921")
        self.assertTrue(s.blocks("002"))
        for a, b in product("0123456789", repeat=2):
            self.assertTrue(s.blocks(a+"002"+b))

    def test_bad_inputs(self):
        for word in ["+", "101x", "１", "٠١"]:
            with self.assertRaises(ValueError):
                s.scan(word)
        for test in (lambda: s.support(-1), lambda: s.start(3), lambda: s.triples([]),
                     lambda: s.triples([0]*1000), lambda: list(s.sequence(0)),
                     lambda: s.direct([(1, 0, 0, 10)])):
            with self.assertRaises(ValueError):
                test()

    def test_report(self):
        data = json.loads(s.REPORT.read_text())
        reduced = s.summary()
        self.assertEqual(reduced, {k: data[k] for k in reduced})
        for r in reduced["examples"]:
            n, count = r["width"], r["blockers"]
            self.assertEqual(count, 10**n-s.support(n)-10*s.support(n-1)+r["both"])
        self.assertEqual(data["central_triples"], dict(triples=1000, without_parent=512,
                         last_input=1198990, last_output=2197901, last_middle="979"))
        self.assertEqual(data["direct"][-1]["blockers"], 995156286)

    @skipUnless(s.ENGINE.exists(), "build decimal_obstruction")
    def test_native(self):
        rows = s.native(6)
        self.assertEqual(s.direct(rows), json.loads(s.REPORT.read_text())["direct"][:6])
        rows[2] = rows[2][:-1]+(1+rows[2][-1],)
        with self.assertRaises(ValueError):
            s.direct(rows)

    def test_formal(self):
        data = json.loads(s.LEAN.read_text())
        self.assertEqual(data["kernel_replay"], ["leanchecker", "nanoda_bin"])
        self.assertEqual(data["wrong_proof_rejected_by_both"], s.KEYS[0])
        self.assertEqual(set(data["inputs"]), {"formal/"+m+".lean" for m in s.MODULES})
        for key in s.KEYS:
            self.assertTrue(any(line.startswith("theorem "+key+" ") for line in data["statements"]),
                            key)
        for path, digest in data["inputs"].items():
            self.assertEqual(sha256((s.ROOT/path).read_bytes()).hexdigest(), digest, path)
