import copy
import json
from pathlib import Path
import subprocess
from tempfile import TemporaryDirectory
import unittest

from scripts import decimal_frequency as f, decimal_guard_100m as g


def records(data):
    """Re-encode the shared report in the two independent formats."""
    fast, audit = [], []

    def both(name, values):
        text = " ".join(map(str, [name, *values]))
        fast.append(text)
        audit.append(text)

    both("tree", data["tree"])
    for tag, section in [("peak", "from_103"), ("core", "general")]:
        both(tag, data[tag])
        for d, k, n, m, v, e, top in data[section]:
            a, b = data["dense_moves"] if section == "general" and d == 0 else (n, m)
            fast.append(f"layer {d} {k} {k} {n} {m} {v} {e} {top}")
            audit.append(f"audit {d} {k} {a} {b} {v} {e} {top}")
    both("bound", [data["max_tight_hits"]])
    return "\n".join(fast), "\n".join(audit)


class DecimalFrequency(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.info = json.loads(f.REPORT.read_text())
        cls.guard = json.loads(g.REPORT.read_text())
        cls.data = cls.info["finite"]

    def test_examples_and_report(self):
        self.assertEqual(f.report(self.data), self.info)
        a, b = self.info["rate"]
        self.assertLess(11*a, b)
        for n, visits in self.info["examples"].items():
            t = visits[-1]
            self.assertEqual(b*len(visits)-a*t, 2380+23*(visits[0] == 0))
            self.assertEqual(f.bounds.trace(int(n), t)[1], visits)
        self.assertEqual(self.info["price_word_length"], 336)

    def test_control_prefix(self):
        with TemporaryDirectory() as tmp:
            work = Path(tmp)
            plan = g.Plan(50, 200, 128, 25, 256, 36)
            report = g.verify(work, plan)
            mid = g.middle(g.orbit.direct(196, 200).splitlines()[-1][5:],
                           report["first"]["fixed_pairs"])
            end = g.orbit.direct(mid, 25)
            depth = report["second"]["fixed_pairs"]
            s = g.suffix(work/"tail.cuts", end, depth)
            self.assertEqual(len(s["steps"]), 9)
            self.assertEqual(s["last_sums"], [int(a)+int(b) for a, b in zip(
                end.splitlines()[-1][5:5+depth], end.splitlines()[-1][::-1])])
            with self.assertRaises(ValueError):
                g.suffix(work/"tail.cuts", end, depth, 26)

    def test_guard(self):
        self.assertEqual(f.anchor(self.guard), self.info["guard"])
        self.assertEqual(self.info["guard"]["intercept"], 1103)
        d = copy.deepcopy(self.guard)
        d["second"]["suffix"]["steps"][0][2] = 9
        with self.assertRaises(ValueError):
            f.anchor(d)
        data = b"\xff\xff"+bytes(range(19))+bytes(range(20, 37))
        self.assertEqual(f.bounds.prefix_price(data, (1, 4)), 4)
        for q in ((), (1,), (0,), (19,), (1, -1)):
            with self.assertRaises(ValueError):
                f.bounds.prefix_price(data, q)

    def test_cut_preimages(self):
        # Enumerate the extensions by ordinary division of whole blocks.
        for m, r, p, c, gbit, pos in ((2, 0, 13, 0, 0, 0), (2, 1, 12, 0, 1, 0),
                                     (2, 0, 4, 1, 1, 1), (2, 0, 8, 0, 0, 1)):
            row = m, r, p, c, gbit, pos
            by_target = {}
            for a in range(1, 19):
                for b in range(19):
                    if (r and (a, b) != (p, 9)) or (not r and (b, a//10) != (p, c)):
                        continue
                    for inner in (0, 1):
                        left = str(a*10+b+inner)
                        right = str(a+10*b).zfill(2)[::-1]
                        if (len(left)-2 != gbit or left[:pos] != right[:pos]
                                or left[pos] == right[pos]):
                            continue
                        out = tuple(int(left[i])+int(right[i]) for i in range(2))
                        by_target.setdefault(out, set()).add((a, b))
            self.assertTrue(by_target)
            for target, expected in by_target.items():
                self.assertEqual(f.previous(row, {target}), expected)

    def test_dual_read(self):
        x, y = records(self.data)
        self.assertEqual(f.compare(x, y), self.data)
        for damaged in (y.replace("audit 3 ", "audit 4 "), y.replace(" 22\n", " 21\n"),
                        y+"\nextra", y.replace("core", "tm")):
            with self.assertRaises(ValueError):
                f.compare(x, damaged)

    def test_limits(self):
        for key, index, value in (("peak", 2, 102), ("peak", 3, 12), ("peak", 4, 13)):
            d = copy.deepcopy(self.data)
            d[key][index] = value
            with self.assertRaises(ValueError):
                f.validate(d)
        for section, column, value in (("general", 4, 1), ("general", -1, 23),
                                        ("from_103", -1, 60), ("from_103", 0, 15)):
            d = copy.deepcopy(self.data)
            d[section][-1][column] = value
            with self.assertRaises(ValueError):
                f.validate(d)

    def test_cut_equations(self):
        text = subprocess.check_output([f.bounds.ENGINE/"audit_decimal_streak", "rules"],
                                       text=True)
        f.check_rules(text)
        with self.assertRaises(ValueError):
            f.check_rules(text.split("\n", 1)[1])
