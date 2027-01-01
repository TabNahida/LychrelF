"""Check both proof formats, archived upper witnesses and the two native kernels."""
from collections import Counter
import json
import lzma
import random
import subprocess
import unittest

from scripts import decimal_seven_pairs as s


class SevenLocal(unittest.TestCase):
    def test_index(self):
        self.assertEqual(s.digits(s.FIRST, 7), s.dd.decode("1000000"))
        self.assertEqual(s.digits(s.STOP-1, 7), bytes([18])*7)
        self.assertEqual(s.interval(0)[0], s.FIRST)
        self.assertEqual(s.interval(s.COUNT-1)[1], s.STOP)
        for i in (-1, s.COUNT):
            with self.assertRaises(ValueError):
                s.interval(i)
        with self.assertRaises(ValueError):
            s.digits(s.STOP, 7)
        with self.assertRaises(ValueError):
            s.unpack(0)
        self.assertEqual([s.unpack(i) for i in (1, 2, 11, 12, 220, 221, 638, 639)],
                         ["_", "0", "9", "0_", "I9", "00_", "1I9", "20_"])

    def test_slowest(self):
        records = s.shortest()
        self.assertEqual(sum(z["count"] for z in records), 4807572)
        self.assertEqual([len(z["profiles"]) for z in records], [12]*10)
        for z in ("_", "7", "62_", "IIB00AF003", "A"*50+"8"):
            starts = [s.dd.example(s.dd.decode(w), z) for w in s.SLOW]
            terms = {str(int(x)+int(x[::-1])) for x in starts}
            self.assertEqual(len(terms), 10)
            self.assertEqual(len({int(y)+int(y[::-1]) for y in terms}), 1)
        self.assertEqual(records[0]["start"], "6000099000369962959")
        self.assertEqual(records[0]["palindrome"], "883796667726627958723327859726627766697388")
        for z in records:
            self.assertEqual(s.time(s.dd.decode(z["word"]), "630", 46), 0)
        with self.assertRaises(ValueError):
            s.check_middle(int("F5926II", 19), 46, "630")

    def test_positive_times(self):
        # An initially palindromic split does not make the minimum zero.
        self.assertEqual(s.time(s.dd.decode("2000000"), "_", 1), 1)
        for bad in ("0000000", "123456", "J000000", "12345678"):
            with self.assertRaises(ValueError):
                s.lookup(bad)

    def test_invalid_tree(self):
        bad = [
            ["1 1 0 0"],                         # equal ends
            ["H 1 1 0"],                         # self reference
            ["H 2 0 0"],                         # wrong time
            ["H 1 0 0", "8 2 1 1", "H 2 1 1"],  # wrong successor
            ["H 1 0 0", "H 1 "+"1 "*19],          # not 19 extensions
            ["H 1 0 0", "! HI5432I 1 07486_"],   # wrong root
        ]
        for lines in bad:
            with self.assertRaises(ValueError):
                s.read_tree(lines)

    def test_unjustified_restriction(self):
        # A shortened child cannot keep a carry restriction at a different cut.
        for part in (bytes([8]), b""):
            nodes = [(b"", 0, ()), (part, 1, (0,))]
            with self.assertRaisesRegex(ValueError, "carry restriction"):
                s.read_node("H 2 1 1", nodes, 45)

    def test_bad_block(self):
        with self.assertRaises(ValueError):
            s.parse_line(1, b"0 "+b"a"*64+b" \n")
        header = b"times 2"+b" 0"*46+b"\nwidths"+b" 0"*28+b"\n"
        self.assertEqual(s.parse(3, 5, b"3\n4\n"+header)[2], [3, 4])
        for line in (b"3\n3\n", b"3\n5\n", b"4\n3\n", b"3\n"):
            with self.assertRaises(ValueError):
                s.parse(3, 5, line+header)


class SevenData(unittest.TestCase):
    def test_lower(self):
        nodes, roots = s.lower()
        r = json.loads(s.REPORT.read_text())
        self.assertEqual(len(nodes)-1, r["lower_nodes"])
        self.assertEqual(len(roots), r["runner_up"])
        self.assertEqual(sorted(roots), sorted(r["step46"]))
        self.assertEqual(len(roots), 107)
        self.assertEqual(sum(len(c) == 1 for _, _, c in nodes), r['locked'])
        self.assertEqual(sum(len(c) == 19 for q, t, c in nodes), r["splits"])
        with lzma.open(s.LOWER, "rt") as stream:
            lines = list(stream)
        index = next(i for i, line in enumerate(lines) if line.startswith("! "))
        lines[index] = lines[index].rsplit(" ", 1)[0]+" _"
        with self.assertRaises(ValueError):
            s.read_tree(lines)

    def test_certificate(self):
        from scripts import proof_replay as pr
        r = json.loads(s.PROOF.read_text())
        for k, v in r["inputs"].items():
            self.assertEqual(pr.replay.digest(s.ROOT/k), v)
        v = json.loads((s.ROOT/"results/decimal_seven_pairs_46_lean.json").read_text())
        for z in (r, v):
            self.assertEqual(z["kernel_replay"], ["leanchecker", "nanoda_bin"])
            self.assertTrue(z["wrong_proof_rejected_by_both"])
        self.assertEqual(pr.replay.digest(s.LOWER), v["certificate"])
        self.assertEqual(pr.replay.digest(s.PROOF), v["base"])
        files = {name+".lean": s.digest(body.encode()) for name, body in s.lean_tree(*s.lower())}
        self.assertEqual(files, v["sources"])

    def test_census(self):
        r = json.loads(s.REPORT.read_text())
        for path, k in ((s.QUICK, "quick"), (s.TABLE, "exceptions"), (s.LOWER, "certificate")):
            self.assertEqual(s.dd.db.digest(path), r[k])
        self.assertEqual(r["words"], 846825858)
        self.assertEqual(r["words"], r["short_witnesses"]+r["exception_count"])
        self.assertEqual(r["slowest"], list(s.SLOW))
        self.assertEqual(r["maximum"], 47)
        self.assertEqual(len(r["block_sha256"]), s.COUNT)
        for key in ("witness_widths", "witness_times"):
            self.assertEqual(sum(r[key].values()), s.STOP-s.FIRST)
        count = Counter()
        for v, t, m in s.rows():
            count[t] += 1
            if t >= 46:
                s.check_middle(v, t, m)
        self.assertEqual(s.nonzero(count), r["exception_times"])
        self.assertEqual((count[47], count[46]), (10, r["runner_up"]))


@unittest.skipUnless(s.DIRECT.is_file() and s.AUDIT.is_file(),
                     "build decimal_seven_pairs and audit_decimal_seven_pairs")
class SevenNative(unittest.TestCase):
    def test_native(self):
        rng = random.Random(196)
        for a in (s.FIRST, s.STOP-40, *(rng.randrange(s.FIRST, s.STOP-40) for _ in range(4))):
            b = a+40
            raw = s.codes([2, 45, a, b])
            short = s.codes(["pack", a, b], raw)
            self.assertEqual(s.codes(["expand", a, b], short), raw)
            t, w, misses = s.parse(a, b, s.audit(a, b, raw))
            seen = []
            for i, k in enumerate(map(int, raw.split())):
                if k:
                    m = s.unpack(k)
                    hit = s.time(s.digits(a+i, 7), m, 45)
                    self.assertGreater(hit, 0)
                    t[hit] -= 1
                    w[s.check_middle(a+i, hit, m)] -= 1
                else:
                    seen.append(a+i)
            self.assertEqual(sum(map(abs, t[1:]+w)), 0)
            self.assertEqual(seen, misses)

    def test_reject(self):
        v = int("F5926II", 19)
        for args, src in (([s.DIRECT, "expand", str(v), str(v+1)], b"1\n"),
                          ([s.AUDIT, str(v), str(v+1), "45"], b"1\n"),
                          ([s.AUDIT, str(v), str(v+1), "45"], b"0\n0\n"),
                          ([s.DIRECT, "3", "45"], b"1\n")):
            p = subprocess.run(args, input=src, capture_output=True)
            self.assertNotEqual(p.returncode, 0)

    def test_lookup(self):
        for w, t in (("1000000", 1), ("F5926II", 47), ("HI5432I", 46)):
            data = s.lookup(w)
            self.assertEqual(data["witnessed_time"], t)
            self.assertEqual(data["minimum_proved"], t >= 46)


if __name__ == "__main__":
    unittest.main()
