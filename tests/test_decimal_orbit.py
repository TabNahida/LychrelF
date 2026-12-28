import json
import random
import unittest

from scripts import decimal_orbit as d


class DecimalOrbit(unittest.TestCase):
    def test_native(self):
        self.assertEqual(d.controls(), 44)
        for args in (("010", 2), (196, 0), ("123X", 7), (196, 100000001), (196, -1)):
            with self.assertRaises(ValueError):
                d.db.run("decimal_orbit", *args)

    def test_word_arithmetic(self):
        from scripts import decimal_bytes
        from hashlib import sha256
        self.assertEqual(decimal_bytes.exhaustive(), 260642)
        proof = json.loads(decimal_bytes.REPORT.read_text())
        self.assertEqual(proof["wrong_proof_rejected_by_both"], "DecimalBytes.decimal")
        path = "formal/DecimalBytes.lean"
        self.assertEqual(proof["inputs"][path], sha256((d.ROOT/path).read_bytes()).hexdigest())

    def test_resume_from_stdin(self):
        from pathlib import Path
        from tempfile import TemporaryDirectory
        with TemporaryDirectory() as tmp:
            p = Path(tmp)/"point.dec"
            for token in ("", "  ", "0", "01", "10 9", "1X", "-1"):
                p.write_text(token)
                with self.assertRaises(ValueError):
                    d.db.run("decimal_orbit", "-", 129, source=p)
            s = "1"+"096"*70
            p.write_text(s+"\n")
            self.assertEqual(d.db.run("decimal_orbit", "-", 129, source=p), d.direct(s, 129))

    def test_prefix_for_all_carries(self):
        rng = random.Random(512)
        for _ in range(512):
            length = rng.randrange(1, 40)
            high = str(rng.randrange(10**(length-1), 10**length))
            low = str(rng.randrange(10**length)).zfill(length)
            q = [int(x)+int(y) for x, y in zip(high, low[::-1])]
            if all(k == 9 for k in q):
                with self.assertRaises(ValueError):
                    d.prefix_step(q)
                continue
            a, b = d.prefix_step(q)
            self.assertEqual(len(a), len(b))
            for middle in ("", "0", "9", "999", "862691802", "1234567890"):
                n = high+middle+low
                s = str(int(n)+int(n[::-1]))
                self.assertEqual(a, list(map(int, s[:len(a)])))
                self.assertEqual(b, list(map(int, s[::-1][:len(b)])))
        with self.assertRaises(ValueError):
            d.continuation("196")
        with self.assertRaises(ValueError):
            d.continuation("1001", 2, 1)

    def test_trace_and_damage(self):
        t = 10000
        transcript = d.direct("196", t)
        r = d.report(transcript, t)
        self.assertEqual((r["digits"], r["records"][-1]), (4159, [9777, 28]))
        self.assertEqual(d.encode(51), "z")
        self.assertEqual(d.encode(52), "[52]")
        for a, b in (("hits", "hits 0"), ("first A", "first B"), ("growth ", "growth 0"),
                     ("mismatch ", "mismatch 0 "), ("last ", "last 0")):
            with self.assertRaises(ValueError):
                d.report(transcript.replace(a, b), t)

    def test_report(self):
        data = json.loads(d.REPORT.read_text())
        self.assertEqual(data["seed"], 196)
        short, long = data["trajectories"]
        for r, t in zip((short, long), d.LENGTHS):
            self.assertEqual(r["steps"], t)
            self.assertEqual(r["hits"], [])
            self.assertEqual(sum(r["first_mismatch"]), t+1)
            q = [int(s, 19) for s in "".join(r["sums"])]
            self.assertEqual(len(q), 512)
            self.assertEqual(q[:64], [int(a)+int(b) for a, b in zip(
                r["initial_digits"], r["final_digits"][::-1])])
            self.assertEqual(r["continuation"], d.fixed_prefix(q, d.LENGTH_EXTENSION[t]))
            with self.assertRaises(ValueError):
                d.fixed_prefix(q, d.LENGTH_EXTENSION[t]+1)
            self.assertLess(r["continuation"]["max_agreement"], 13)
            self.assertEqual(r["records"][-1][1]+1, len(r["first_mismatch"]))
        self.assertEqual(long["records"][:len(short["records"])], short["records"])
        self.assertEqual([short["digits"], long["digits"]], [414302, 4139969])
        self.assertEqual(long["records"][-1], [5277641, 40])
        self.assertEqual(long["first_mismatch"][-1], 1)
