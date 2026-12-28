import json
from math import prod
from pathlib import Path
from tempfile import TemporaryDirectory
import unittest

from scripts import decimal_lifetime as d


class DecimalLifetime(unittest.TestCase):
    def test_profiles_and_replay(self):
        data = json.loads(d.REPORT.read_text())
        self.assertEqual(data["partition"], d.db.digest(d.TREE))
        self.assertEqual(data["signature"], list(d.SIGNATURE))
        for case in data["systems"]:
            p = len(case["growth"])
            self.assertEqual(d.SYSTEMS[p], (case["growth"], case["carry"], case["fee"]))
            frames, profile = d.exterior(p)
            self.assertEqual(profile, case["exterior"])
            self.assertEqual(profile["compare"], 58 if p == 11 else 71)
            counts = []
            for hit in case["shortest"]:
                ways = 0
                for c in hit["cases"]:
                    i, q, z = c["phase"], c["sums"], c["center"]
                    self.assertEqual(hit["gap"], 2*len(q)+len(z))
                    ways += prod(min(a+1,19-a) for a in q)
                    for depth in (profile["compare"], 129):
                        d.replay(p, frames[i], d.sample(q, z), depth, hit["rounds"])
                self.assertEqual(hit["count"], ways)
                counts.append((hit["gap"], ways))
            if p == 11:
                self.assertEqual(counts, [(2, 3), (6, 520), (15, 3919455)])
                bonus, basic = case["tables"]
                self.assertEqual(basic["maximum"][0], 27)
                self.assertEqual(basic["maximum"][14], -23)
                self.assertEqual(bonus["maximum"][14], 32)
            else:
                self.assertEqual(counts, [(2, 7), (7, 180)])
                self.assertEqual(case["tables"][0]["maximum"][1], -3)
                self.assertEqual(case["tables"][0]["maximum"][4], -25)

    def test_padding_and_complement(self):
        for s in ("0", "5", "42", "27", "0755", "23007", "99078", "36450"):
            for e in (0, 1):
                for c in (0, 1):
                    t = d.add(s, e, c)
                    front = d.add("1"+s+"8", e, c)
                    self.assertEqual(front, None if t is None else str(9*c)+t+str(9-9*c))
                    other = d.add("".join(str(9-int(x)) for x in s), e, 1-c)
                    self.assertEqual(other, None if t is None else "".join(str(9-int(x)) for x in t))
        self.assertEqual(d.strip("129478"), "94")
        self.assertEqual(d.strip("0189"), "")
        for p in (11, 12):
            d.boundary(p)

    def test_every_phase_is_tight(self):
        table = json.loads(d.REPORT.read_text())["systems"][0]["tables"][-1]
        examples = ("92506", "5", "0", "02", "015", "946", "075", "9994366", "993012",
                    "003953", "025997")
        self.assertEqual([4*d.lifetime(11, i, s)[0]-11*len(s) for i, s in enumerate(examples)],
                         table["by_phase"])

    def test_actual_fingerprint(self):
        for digit in "0123456789":
            s = d.sample(d.SIGNATURE, digit)
            t = d.add(s, 0, 0)
            self.assertIsNotNone(t)
            self.assertEqual(len(s)-len(d.strip(t)), 8)
        for q in (d.SIGNATURE, (18, 9, 9, 9), (13, 1, 14, 8)):
            for e in (0, 1):
                for flip in (True, False):
                    for gap in ("928", "3", "09", ""):
                        s = d.sample(q, gap)
                        t = d.add(s, e, 0)
                        if flip:
                            t = "".join(str(9-int(x)) for x in t)
                        u = d.strip(t)
                        if not u or int(u[0])+int(u[-1]) < 10:
                            continue
                        loss = len(s)-len(u)
                        self.assertTrue(any(d.sums(u)[:len(z)] == z and
                                            (loss == step if z else loss >= step)
                                            for z, step in d.destinations(q, e, flip)))

    def test_tampering(self):
        with TemporaryDirectory() as tmp:
            f = Path(tmp)/"scores"
            zero = " ".join(["0"]*(d.CAP+1))
            bad = [f"{i} {c} {zero}\n" for i in range(11) for c in d.ALPHABET[10:]]
            for lines in (bad[:-1], bad+bad[:1], bad):
                f.write_text("".join(lines))
                with self.assertRaises(ValueError):
                    d.certify(f, 11, 0)
        for s in ("5", "Z", "", "A"*16):
            with self.assertRaises(ValueError):
                d.decode(s)

    def test_proof_sources(self):
        programs, keys = d.lean_program(json.loads(d.REPORT.read_text()))
        for name, text in programs.items():
            self.assertEqual(text, (d.ROOT/"formal"/f"{name}.lean").read_text())
        report = json.loads((d.ROOT/"results/decimal_lifetime_lean.json").read_text())
        self.assertEqual(report["wrong_proof_rejected_by_both"], keys[0])
        for path, sha in report["inputs"].items():
            self.assertEqual(d.db.digest(d.ROOT/path)["sha256"], sha)
        for key in keys:
            self.assertTrue(any(s.startswith("theorem "+key+" ") for s in report["statements"]))
