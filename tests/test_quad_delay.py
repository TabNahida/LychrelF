"""Independent arithmetic and the boundaries used by the quaternary proof."""
from itertools import product
import json
import unittest

from scripts import quad_delay as q


def direct(gate, s):
    for i in range(3):
        a, f = gate[2*i:2*i+2]
        n = int("0"+s, 4)+int("0"+s[::-1], 4)+f
        carry, z = divmod(n, 4**len(s))
        if carry != a:
            return None
        s = q.digits(z).zfill(len(s))
    return str(gate[6])+s


class TestDelay(unittest.TestCase):
    def test_add(self):
        for x in range(1, 4097):
            self.assertEqual(q.add(x), x+int(q.digits(x)[::-1], 4))

    def test_all_centers(self):
        for bits in product(range(2), repeat=6):
            for high in range(4):
                gate = bits+(high,)
                for d in range(-1, 4):
                    z = direct(gate, "" if d < 0 else str(d))
                    self.assertEqual(q.terminal(gate, d),
                                     None if z is None else sum(map(int, z)))

    def test_one_layer(self):
        for gate in (q.G, q.J):
            for size in range(2, 6):
                for tup in product("0123", repeat=size):
                    s = "".join(tup)
                    out = direct(gate, s)
                    sums = int(s[0])+int(s[-1])
                    found = []
                    for t, child in q.moves(gate, sums):
                        inner = direct(child, s[1:-1])
                        if inner is not None:
                            found.append(str(gate[6])+inner+str(t-gate[6]))
                    self.assertEqual(found, [out] if out is not None else [])

    def test_bad_prefix(self):
        pending = [q.G]
        for s in (6, 4, 3, 5):
            pending = [step for p in pending for out, step in q.moves(p, s) if out == s]
        self.assertEqual(pending, [q.J])

    def test_hints(self):
        h = q.Hints()
        self.assertEqual(h.lean(), q.DATA.read_text())
        r = h.fork_origin()
        self.assertFalse(list(q.continuations(h.tree, r, 11)))
        for m in (12, 13, 14):
            xs = list(q.continuations(h.tree, r, m))
            self.assertEqual(len(set(xs)), 2*7**(m//2-6)*4**(m%2))
            self.assertEqual(sum(q.members(n)[1] for n in xs), 324*4**(m-12))

    def test_late_failure(self):
        n = 5496089208029838320
        self.assertTrue(q.survives(n, 32, require_frame=False))
        self.assertFalse(q.survives(n, 32))
        for _ in range(66):
            n = q.add(n)
        self.assertTrue(q.digits(n).endswith("30"))
        for _ in range(3):
            n = q.add(n)
        self.assertEqual(len(q.digits(n)), 56)

    def test_minimum(self):
        r = q.report(q.TRACES.read_text())
        self.assertEqual(r, json.loads(q.REPORT.read_text()))
        self.assertEqual((r["classes_checked"], r["delayed_inputs_at_minimum"]),
                         (21137602, 575424))
        self.assertEqual(r["merge_after_two"], 11864891970935974230)
        for item in r["witnesses"]:
            x = q.trace(item["least"])[27]
            self.assertEqual(q.digits(x)[-9:], "3"+"0"*8)

    def test_reject_changed_weight(self):
        with self.assertRaises(ValueError):
            q.report(q.TRACES.read_text().replace(" 559872", " 559871"))


if __name__ == "__main__":
    unittest.main()
