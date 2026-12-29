import json
from pathlib import Path
from tempfile import TemporaryDirectory
import unittest

from scripts import decimal_guard_100m as g
from tests.test_decimal_guard import split_words


class DecimalTwoLegs(unittest.TestCase):
    def test_checks(self):
        self.assertEqual(g.checked("info\nchecked 6 7 3 4 5\n"), (6, 7, 3, 4, 5))
        for text in ("done", "checked 1 2 3", "checked 1 2 3 4 5\n"*2):
            with self.assertRaises(ValueError):
                g.checked(text)
        self.assertEqual(g.middle("12345", 2), "1245")
        for n in (0, 3, -1):
            with self.assertRaises(ValueError):
                g.middle("12345", n)

    def test_literal_words(self):
        with TemporaryDirectory() as tmp:
            report = g.controls(Path(tmp))
        steps = report["through"]
        ref = g.orbit.direct(196, steps).splitlines()
        depth = report["second"]["fixed_pairs"]
        for middle in ("", "7", "00", "1890000999999999"):
            for word in split_words(report["zeros"], middle):
                trace = g.orbit.direct(word, steps).splitlines()
                self.assertEqual(trace[:4], ref[:4])
                self.assertEqual(g.middle(trace[-1][5:], depth), g.middle(ref[-1][5:], depth))

    def test_audit_and_rejection(self):
        plan = g.Plan(50, 200, 128, 25, 256, 36)
        with TemporaryDirectory() as tmp:
            work = Path(tmp)
            expected = g.verify(work, plan)
            self.assertEqual(g.verify(work, plan, read=True), expected)
            self.assertEqual((work/"main.cuts").read_bytes(),
                             g.guard.small(plan.zeros, plan.steps, plan.cap)[0])
            for name in ("main.cuts", "tail.cuts"):
                path = work/name
                original = path.read_bytes()
                for bad in (bytes([original[0] ^ 1])+original[1:], original[:-1], original+b"0"):
                    path.write_bytes(bad)
                    with self.assertRaises(ValueError):
                        g.verify(work, plan, read=True)
                path.write_bytes(original)
            (work/"paired.txt").write_text("damaged")
            with self.assertRaises(ValueError):
                g.verify(work, plan, read=True)

    def test_long_report(self):
        data = json.loads(g.REPORT.read_text())
        self.assertEqual((data["through"], data["minimum_width"], data["splits"]),
                         (100733730, 33333340, 56))
        a, b = data["first"], data["second"]
        self.assertEqual((a["fixed_pairs"], b["fixed_pairs"]), (134171, 5))
        self.assertEqual(a["steps"]+b["steps"], data["through"])
        for row in (a, b):
            self.assertEqual(row["cuts"]["bytes"], 8*row["steps"])
            self.assertLessEqual(row["tail_states"], row["steps"]*row["cap"])
            self.assertLessEqual(row["sum_of_lengths"], 12*row["steps"])
        replay = json.loads(g.replay.REPORT.read_text())
        self.assertEqual(a["transcript_sha256"], replay["combined_sha256"])
        segments = data["segments"]
        self.assertEqual(len(segments), 50)
        for i, s in enumerate(segments):
            self.assertEqual((s["start"], s["stop"]), (i*g.FULL.chunk, (i+1)*g.FULL.chunk))
        for row in replay["segments"]:
            s = segments[row["stop"]//g.FULL.chunk-1]
            self.assertEqual(s["integer_sha256"], row["integer_sha256"])
            if s["start"] == row["start"]:
                self.assertEqual(s, row)


if __name__ == "__main__":
    unittest.main()
