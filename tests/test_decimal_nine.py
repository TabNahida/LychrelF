"""Count real inputs, check literal orbits and bind the two nine-step proofs to their graphs."""
from dataclasses import replace
from hashlib import sha256
from itertools import product
import json
import lzma
import subprocess
import unittest

from scripts import decimal_nine as m, decimal_nine_open as op


def orbit(x, limit):
    for _ in range(limit+1):
        yield str(x)
        x += int(str(x)[::-1])


def options(q):
    return [(str(a), str(q-a)) for a in range(10) if 0 <= q-a < 10]


class Nine(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.raw = lzma.decompress(m.ARCHIVE.read_bytes())
        cls.graphs = m.parse(cls.raw)
        cls.nodes = cls.graphs[0]
        cls.free, cls.one = op.openings(cls.nodes)

    def test_counts(self):
        result = m.summary(self.raw, self.graphs)
        self.assertEqual(json.loads(json.dumps(result)), json.loads(m.REPORT.read_text()))
        self.assertEqual(op.summary(self.raw, self.nodes), json.loads(op.REPORT.read_text()))
        self.assertEqual([m.weight(i) for i in range(19)], [len(options(i)) for i in range(19)])
        for p, nodes in self.graphs.items():
            count = [int(z.centre is not None) for z in nodes]
            first = 13 if p == 0 else 6
            for d in range(40):
                if d >= first and not (p == 1 and d == 7):
                    length = 16+p+2*d
                    self.assertGreaterEqual(count[0]*m.outer_weight(p),
                                            10**(m.PARAMS[p][3]*length//200-8))
                count = m.multiply(nodes, count)

    def test_twins(self):
        single = list(orbit(196, 234))
        for p, nodes in self.graphs.items():
            for d in ([13, 14, 20, 21, 22, 30] if p == 0 else [6, 8, 13, 14, 15, 29]):
                word = m.witness(p, nodes, d)
                self.assertEqual(len(word), 16+p+2*d)
                distance = len(word)-3-p
                twin = list(orbit(196*(10**distance+1), 234))
                examples = [word]
                # Change the splits of the first eight sums, including the leading pair.
                left, right = [], []
                for i, q in enumerate(m.OUTER[p]):
                    a, b = next((a, b) for a, b in options(q) if i or a != "0")
                    left.append(a)
                    right.append(b)
                examples.append("".join(left)+word[8:-8]+"".join(right[::-1]))
                for w in examples:
                    images = list(orbit(int(w), 234))
                    self.assertEqual(m.replay(w), twin[9])
                    self.assertEqual(images[9:], twin[9:])
                    self.assertFalse(any(s == s[::-1] for s in images[:9]))
                    growth = "".join(str(len(b)-len(a)) for a, b in zip(images[:9], images[1:]))
                    self.assertEqual(growth, "010000111" if p else "110000111")
                    self.assertGreater(len(single[-1]), distance)
                    for i, (s, actual) in enumerate(zip(single, images)):
                        if len(s) > distance:
                            break
                        self.assertEqual(actual == actual[::-1], s == s[::-1])
                        if i >= 9:
                            self.assertEqual(actual, s+s.zfill(distance))

    def test_reject(self):
        n = self.nodes[0]
        i = next(i for i, v in enumerate(self.nodes) if v.centre)
        c = self.nodes[i]
        corrupt = [
            (0, replace(n, modes=n.modes*2)),
            (0, replace(n, lower=10**100)),
            (0, replace(n, edges=n.edges+n.edges[:1])),
            (0, replace(n, edges=((19, 0),))),
            (0, replace(n, edges=((0, 0),))),
            (i, replace(c, centre=(64**9, 0))),
            (i, replace(c, centre=(c.centre[0], 1))),
            (i, replace(c, lower=0)),
        ]
        for j, u in corrupt:
            nodes = self.nodes.copy()
            nodes[j] = u
            with self.assertRaises(ValueError):
                m.inspect(0, nodes)
        for data in [self.raw+b"extra\n", self.raw.replace(b"0 2312", b"1 2312", 1)]:
            with self.assertRaises(ValueError):
                m.parse(data)
        for fn, args in ((op.exponent, (28,)), (op.factor, (-1,)), (m.replay, ("00196",)),
                         (op.validate, ("196", 29)), (op.validate, ("494", 29))):
            with self.assertRaises(ValueError):
                fn(*args)
        self.assertFalse(op.robust(0, 18, 18))
        for v in ["abc", "３", "9\n", "+1", " 12"]:
            with self.assertRaises(ValueError):
                op.example(self.nodes, self.free, self.one, 21, v)

    def test_open(self):
        self.assertEqual(len(self.free), 8)
        self.assertEqual(len(self.one), 8)
        self.assertEqual(op.exponent(16_666_670), 20_499_996)
        for r in range(50):
            self.assertGreaterEqual(op.factor(r), 10**max(0, r-2))
        for pairs in [21, 22, 28]:
            for middle in ["", "0", "1", "02", "001", "0000", "0100", "45678",
                           "00"+"9"*80+"00", "16"+"000123450"+"99"]:
                w = op.example(self.nodes, self.free, self.one, pairs, middle)
                depth = pairs+8
                self.assertEqual(len(w), 2*depth+len(middle))
                if len(middle) >= 4:
                    self.assertEqual(w[depth+2:-depth-2], middle[2:-2])
                row = op.validate(w, depth)
                self.assertEqual(len(row[depth:-depth]), len(middle)+5)
                self.assertEqual(row, list(orbit(int(w), 9))[-1])

    def test_free_digits(self):
        template = op.example(self.nodes, self.free, self.one, 21, "0000")
        q = int(template[29])+int(template[-30])
        seen = set()
        for z in (7, 8):
            for (a, b), (c, d) in product(options(q), options(z)):
                for mid in ("", "000", "999", "49059"):
                    w = template[:29]+a+c+mid+d+b+template[-29:]
                    seen.add(w)
                    op.validate(w, 29)
        self.assertEqual(len(seen), 153*4)

    def test_tips(self):
        for i, group in self.one.items():
            total = 0
            for x, y, q, d, _ in group:
                self.assertIn(x, self.nodes[i].modes)
                self.assertTrue(m.edge(x, y, q))
                for a, b in options(q):
                    w = a+str(d)+b
                    for low, high, delay in m.fields(x):
                        val = int(w)+int(w[::-1])+low
                        carry, v = divmod(val, 10**len(w))
                        self.assertEqual(high, carry)
                        w = ("" if delay == -1 else str(delay))+str(v).zfill(len(w))
                    self.assertEqual(w[0]+w[-1], "00")
                    total += 1
            self.assertEqual(total, 11)

    def test_proofs(self):
        base = dict(m.programs(0, self.nodes))
        for module, extra in ((m, dict(m.programs(1, self.graphs[1]), NineDecimal=m.FINAL)),
                              (op, dict(op.programs(self.nodes)))):
            z = json.loads(module.PROOF.read_text())
            self.assertEqual(z["kernel_replay"], ["leanchecker", "nanoda_bin"])
            self.assertEqual(z["wrong_proof_rejected_by_both"], module.KEYS[0])
            self.assertEqual(z["graph_sha256"], sha256(self.raw).hexdigest())
            fixed = module.MODULES+(m.CHECKPOINTS if module is m else ())
            self.assertEqual(z["inputs"], {"formal/"+k+".lean":
                             sha256((m.ROOT/"formal"/(k+".lean")).read_bytes()).hexdigest()
                             for k in fixed})
            self.assertEqual(z["programs"], {k+".lean": sha256(src.encode()).hexdigest()
                                            for k, src in (base | extra).items()})
            self.assertEqual([s.split()[1] for s in z["statements"] if s.startswith("theorem ")],
                             module.KEYS)

    @unittest.skipUnless(m.ENGINE.is_file(), "build decimal_nine for regeneration")
    def test_native(self):
        self.assertEqual(subprocess.check_output([m.ENGINE]), self.raw)


if __name__ == "__main__":
    unittest.main()
