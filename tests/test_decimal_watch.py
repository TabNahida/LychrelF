"""Check extremal decimal starts using columns, independently of the window solver."""
from hashlib import sha256
import json
import unittest

from scripts import decimal_watch as w
from scripts.return_seeds import step


def orbit(x, rounds):
    a = tuple(map(int, x))
    for _ in range(11*rounds+1):
        yield a
        a = step(10, a)


def pairs(a, d):
    return tuple(x+y for x, y in zip(a[:d], reversed(a)))


class DecimalWatch(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.data = json.loads(w.REPORT.read_text())

    def test_schedule_and_overlap(self):
        rows = self.data["exterior"]
        self.assertEqual([r["words"] for r in rows], [75, 127, 88, 41, 33])
        self.assertEqual([r["paths"] for r in rows], [121, 187, 121, 44, 33])
        self.assertEqual([r["neutral"] for r in rows], [11]*5)
        large = [r for r in rows[0]["excluded"] if r[1] == 19]
        self.assertEqual(large, [[1, 19, 15, 57], [12, 19, 15, 56]])
        (i, start), = rows[0]["overlaps"]
        self.assertEqual((i, len(start)), (36, 107))
        seq = [pairs(x, 54) for x in orbit(start, 2)]
        self.assertEqual(seq[0], seq[11])
        self.assertNotEqual(seq[0], seq[22])
        self.assertFalse(any(r["overlaps"] for r in rows[1:]))

    def test_extremal_starts(self):
        rows = self.data["equality"]
        self.assertEqual([(r["depth"], r["rounds"]) for r in rows],
                         [(54, 14), (55, 1), (55, 2), (55, 3), (56, 1), (56, 2), (57, 1)])
        self.assertEqual([r["digits"] for r in rows], [44356146312344, 4, 524, 13445, 1, 132, 1])
        self.assertEqual([r["profiles"] for r in rows], [879, 4, 16, 21, 1, 8, 1])
        for row in rows:
            d, r = row["depth"], row["rounds"]
            for test in ("sums", "digits"):
                x = row["least_"+test]
                self.assertEqual(len(x), row["width"])
                self.assertEqual(4*r, len(x)-2*d+(25 if d == 54 else 3))
                seq = list(orbit(x, r+1))
                if test == "digits":
                    labels = [(v[:d], v[-d:]) for v in seq[::11]]
                    self.assertEqual(len(set(labels[:-1])), 1)
                    self.assertTrue(all(u != u[::-1] for u in seq[:-11]))
                sums = [pairs(v, d) for v in seq[::11]]
                self.assertEqual(len(set(sums[:-1])), 1)
                self.assertNotEqual(sums[0], sums[-1])

    def test_coalescence(self):
        eq = self.data["equality"][0]
        r = self.data["depth54"]
        self.assertEqual(sum(c["sums"] for c in r["classes"]), eq["sums"])
        self.assertEqual([c["images"] for c in r["classes"]],
                         [[262, 240, 224, 216, 192, 4, 1], [617, 588, 565, 484, 4, 1]])
        a = list(orbit(eq["least_sums"], 15))
        b = list(orbit(eq["least_digits"], 15))
        self.assertEqual(a[7:], b[6:-1])
        self.assertEqual(a[7], tuple(map(int, r["common"])))
        self.assertEqual(len({(x[:54], x[-54:]) for x in a[1:156:11]}), 1)

    def test_checkpoint(self):
        self.assertEqual(sha256(w.DATA.read_bytes()).hexdigest(), self.data["data_sha256"])
        rows = self.data["depth54"]["slices"]
        self.assertEqual([x["rounds"] for x in rows], [i//2+7 for i in range(24)])
        self.assertEqual(sum(row["trials"] for row in rows), 23128636)
        self.assertEqual(sum(row["vertices"] for row in rows), 2192836639)
        self.assertEqual(sum(row["hits"] for row in rows), 699)
        self.assertEqual(sum(row["hits"]-sum(n for _, n in row["excluded_by_steps"])
                             for row in rows), 2)
        self.assertEqual(w.unpack("ajs"), (0, 9, 18))
        self.assertEqual(w.unpack("-"), ())
        with self.assertRaises(ValueError):
            w.unpack("t")

    @unittest.skipUnless((w.ROOT/"build/native/decimal_history").is_file(), "build decimal_history")
    def test_inverse_against_all_small_centers(self):
        requests = []
        expected = []
        for cut in (bytes([0]), bytes([1, 3]), bytes([7, 4, 0]), bytes([6, 9])):
            for n in range(5):
                m = n+sum(u >= 4 for u in cut)
                if not m:
                    continue
                goals = {}
                for x in range(10**n):
                    start = str(x).zfill(n) if n else ""
                    y = w.inner_value(cut, n, x)
                    if y is not None:
                        out = w.packed(w.profile(y))
                        goals.setdefault(out, set()).add(w.packed(w.profile(start)))
                for key in sorted(set(goals) | {"a"*((m+1)//2)}):
                    requests.append(f"{m} {len(cut)} 0 {key} {w.packed(cut).ljust(11, 'a')}\n")
                    expected.append(sorted(goals.get(key, ())))
        answer = w.ds.native(w.ROOT/"build/native/decimal_history", (), "".join(requests), None)
        for row, sol in zip(answer.splitlines(), expected, strict=True):
            stop, *found = row.split()
            self.assertEqual(stop == "0", bool(sol))
            self.assertEqual(found, sol)

    @unittest.skipUnless((w.ROOT/"build/native/decimal_watch").is_file(), "build decimal_watch")
    def test_opposite_directions(self):
        _, groups = next(w.exteriors())
        hard = [groups[i] for i in w.HARD]
        args = w.request(7, *w.LIMITS[0], hard)
        a, b = (w.ds.native(w.ROOT/"build/native/decimal_watch", (str(i),), args, None)
                for i in range(2))
        self.assertEqual(a, b)
        self.assertTrue(a.startswith("L 0 0 77 312\n"))
        self.assertTrue(w.DATA.read_text().startswith(a))

    def test_centers(self):
        for n in range(4):
            for x in range(10**n):
                s = str(x).zfill(n) if n else ""
                v = w.profile(s)
                a = w.middle(v, n)
                self.assertEqual(len(a), n)
                self.assertEqual(w.profile(a), v)
                self.assertLessEqual(a, s)
        self.assertEqual(w.least((8, 0, 14, 0, 8), True), "10707")
        self.assertEqual(w.inner_value([0], 2, 1), "11")
        self.assertIsNone(w.inner_value([0], 1, 8))
        self.assertTrue(w.before((), 0, bytes([0])))
        with self.assertRaises(ValueError):
            w.least((1, 1, 1), True)


if __name__ == "__main__":
    unittest.main()
