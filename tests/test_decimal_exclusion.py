from hashlib import sha256
import json
import unittest

from scripts import decimal_exclusion as x


class DecimalExclusion(unittest.TestCase):
    def test_digit_rules(self):
        for gate in x.GATES:
            d, a, c = gate
            for flags in range(4):
                for q, cells in enumerate(x.moves(gate, flags)):
                    ref = [(s, g) for s, g in x.laps.choices(gate)[q]
                           if not (flags & 1 and s != 2*((q+c) % 10))
                           and not (flags & 2 and (q == 0 or s == (q+c) % 10))]
                    self.assertCountEqual(cells, ref)
                    for s, (base, b, e) in cells:
                        self.assertEqual(base, d)
                        self.assertEqual(q+10*a, d*(s-(q+c) % 10)+b)
                        self.assertEqual(e, (q+c)//10)

    def test_plans_and_cost(self):
        plans = x.plans()
        x.margins(plans)
        report = json.loads(x.REPORT.read_text())
        self.assertEqual(report, x.report(plans, report["case_counts"]))
        self.assertEqual(report["phase_count_one_column"], 31)
        costs = x.costs(plans)
        self.assertEqual(max(costs), 110)
        self.assertEqual([d for d in range(53) if costs[d] == 110], [9, 11])
        self.assertEqual(sum(costs), 5490)
        self.assertEqual([report["case_counts"][p]["last_column"]
                          for p in [10, 13, 17, 23, 27]], [34, 32, 60, 56, 51])

    def test_outer_positions(self):
        expected = json.loads(x.REPORT.read_text())["case_counts"]
        for plan in x.plans():
            p, _, _, rounds = plan
            if expected[p]["last_column"] <= 5:
                self.assertEqual(x.analyze(plan, iter(x.plain(plan))), expected[p])
                self.assertEqual(len(rounds), 1)
        # At phase 34 the actual second addition is needed in this one-column plan.
        with self.assertRaisesRegex(ValueError, "survived"):
            list(x.plain([34, 0, 0, [[0, []]]]))

    def test_projection(self):
        mask, line = x.project({0: 1 << 3, 1: 2, 19: 7}, 3, 2)
        self.assertEqual(line, "keep 2 3 00 10")
        self.assertEqual(mask[1], {0: 3})
        self.assertEqual(mask[2], {0: 3, 1: 1})
        with self.assertRaisesRegex(ValueError, "non-digit"):
            x.project({10: 1}, 2, 2)

    def test_malformed_certificates(self):
        for change in range(4):
            obj = json.loads(x.PLAN.read_text())
            cases = obj["phases"]
            if change == 0:
                cases.pop()
            elif change == 1:
                cases[17][3][2][0] = 1
            elif change == 2:
                cases[23][3][0][1][-1][1] = 473
            else:
                cases[27][3][-1][0] = 2
            with self.assertRaises(ValueError):
                x.validate(obj)
        with self.assertRaises(ValueError):
            x.consume([x.plans()[0]], "0 1 BIG\n")

    def test_lean(self):
        data = json.loads(x.LEAN.read_text())
        self.assertEqual(data["kernel_replay"], ["leanchecker", "nanoda_bin"])
        self.assertIn(data["wrong_proof_rejected_by_both"], x.KEYS)
        for key in x.KEYS:
            self.assertTrue(any(s.startswith("theorem "+key+" ") for s in data["statements"]))
        self.assertEqual(set(data["inputs"]), {"formal/"+m+".lean" for m in x.MODULES})
        for path, digest in data["inputs"].items():
            self.assertEqual(sha256((x.ROOT/path).read_bytes()).hexdigest(), digest)


if __name__ == "__main__":
    unittest.main()
