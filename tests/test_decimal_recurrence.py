"""Several simultaneous decimal palindrome marks and their time coordinates."""
from copy import deepcopy
import json
import subprocess
import unittest

from scripts import decimal_recurrence as rr


class RecurrenceTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.jobs = rr.schedules()
        cls.data = json.loads(rr.REPORT.read_text())

    def lookup(self, w, marks):
        return deepcopy(next(q for q in self.jobs if q[0] == w and q[2] == marks))

    def test_catalog(self):
        d = self.data
        self.assertEqual((d["tests"], d["rounds"]), (191, 236))
        self.assertEqual((d["vertices"], d["arcs"]), (51675762950, 64741217808))
        self.assertEqual(rr.heights(), d["heights"])
        self.assertEqual(d["heights"]["states"], 18*19)
        self.assertEqual(d["heights"]["moves"], 2*18*19)
        answers = [{k: v for k, v in c.items() if k not in ("period", "marks")} for c in d["cases"]]
        self.assertEqual(rr.catalog(self.jobs, answers), d)
        answers[0]["last_column"] += 1
        with self.assertRaises(ValueError):
            rr.catalog(self.jobs, answers)

    def test_bounds(self):
        for report, row in zip(self.data["bounds"], [
                ("0001", 78, 90, [48]),
                ("0001", 195, 189, [156]),
                ("000100011", 205, 242, [9, 36, 108]),
                ("00001110001", 290, 345, [66, 264])], strict=True):
            w, l, r, expected = row
            self.assertEqual(rr.spacing(self.jobs, w, l, r, len(expected)+1), report)
            self.assertEqual(report["span_lower_bounds_from_two_visits"], expected)

    def test_recenter(self):
        pair = self.lookup("0001", [0, 108])
        self.assertEqual(rr.validate(pair), (195, 189))
        self.assertEqual([row[:4] for row in pair[3]],
                         [[0, 195, 297, 40], [1, 303, 189, 27], [0, 195, 297, 0]])
        plan, first, second, message = rr.request(pair)
        self.assertEqual((first, second), (["anchors", 108], ["anchors", 108]))
        self.assertIn("\n1 -303 190 ", message)
        self.assertEqual(len(plan[0][3]), 3)
        backward = self.lookup("0001", [0, 132])
        self.assertEqual(rr.request(backward)[1], ["marks", -132])
        triple = self.lookup("00001110001", [0, 187, 253])
        self.assertEqual(rr.request(triple)[1], ["marks", -187, 66])
        self.assertEqual(rr.validate(triple), (142, 220))

    def test_remove_mark(self):
        jobs = [j for j in self.jobs if j[2] != [0, 108]]
        self.assertEqual(rr.spacing(jobs, "0001", 195, 189, 2)["span_lower_bounds_from_two_visits"],
                         [108])
        with self.assertRaises(ValueError):
            rr.spacing([j for j in jobs if j[1] != 0], "0001", 195, 189, 2)
        # The pair at distance two can be the outermost two of three visits.
        self.assertEqual(rr.minimum_span([(0, 2)], 3), 4)
        self.assertEqual(rr.minimum_span([(0, 1, 2)], 3), 3)

    def test_invalid_projection(self):
        for mode in range(6):
            job = self.lookup("0001", [0, 108])
            if mode == 0:
                job[2][-1] -= 1
            elif mode == 1:
                job[3][1][1] = 107
            elif mode == 2:
                job[3][-1][3] = 1
            elif mode == 3:
                job[3][0][4][0][1] += 1
            elif mode == 4:
                job[3][0][3] = 999
            else:
                job[3][0][0] = 2
            with self.assertRaises(ValueError):
                rr.request(job)

    @unittest.skipUnless(all((rr.periods.BIN/t).is_file() for t in
                             ("decimal_exclusion", "audit_decimal_periods")), "native tools")
    def test_native(self):
        job = self.lookup("0001", [0, 4])
        self.assertEqual(rr.verify(job, 2)["last_column"], 9)
        _, _, _, msg = rr.request(self.lookup("0001", [0, 108]))
        for engine in ("decimal_exclusion", "audit_decimal_periods"):
            # Each program rejects a phase shift before allocating the graph.
            with self.assertRaises(subprocess.CalledProcessError):
                subprocess.run([str(rr.periods.BIN/engine), "anchors", "107"],
                               input=msg, text=True, capture_output=True, check=True)

    def test_lean(self):
        report = json.loads(rr.LEAN.read_text())
        self.assertEqual(report["declarations_checked"], 3203)
        self.assertEqual(report["wrong_proof_rejected_by_both"], rr.KEYS[0])
        for key in rr.KEYS:
            self.assertIn("theorem "+key+" :", "\n".join(report["statements"]))
        self.assertEqual(report["inputs"]["formal/QuarterStripe.lean"],
                         self.data["heights"]["source_sha256"])


if __name__ == "__main__":
    unittest.main()
