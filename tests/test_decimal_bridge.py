"""The 62-million-step source and both sides of every protected join."""
from copy import deepcopy
import json
from pathlib import Path
from tempfile import TemporaryDirectory
import unittest

from scripts import decimal_bridge as bridge


class Bridge(unittest.TestCase):
    def test_source(self):
        before, prior = bridge.previous()
        self.assertEqual(before["width"], 25_662_446)
        self.assertEqual(len(prior), 19)
        self.assertEqual(prior[-1]["width"], 41_388_546)
        with TemporaryDirectory() as d:
            p = Path(d)/"source"
            p.write_bytes(b"196\n")
            with self.assertRaises(ValueError):
                bridge.reference(p)

    def test_rows(self):
        # The reference is shorter than the integers to which the
        # implication is applied. Crossing its middle is intentional.
        cuts, trace, end = "a"*64, "b"*64, "c"*64
        prior = [dict(start=i, stop=i+10, width=24+i//5,
                      integer_sha256=end, transcript_sha256=trace) for i in (0, 10)]
        rows = [[22, 18, 24, 2, 3, 17, 19, cuts, trace, end],
                [18, 14, 26, 2, 3, 17, 19, cuts, trace, end]]
        bridge.verify_rows(rows, 22, prior, 13)
        for j, v in enumerate((17, 12, 25, 11, 14, 9, 121, "g"*64, cuts, trace)):
            bad = deepcopy(rows)
            bad[1][j] = v
            with self.subTest(field=j), self.assertRaises(ValueError):
                bridge.verify_rows(bad, 22, prior, 13)
        with self.assertRaises(ValueError):
            bridge.verify_rows(rows, 22, prior, 14)
        with self.assertRaises(ValueError):
            bridge.verify_rows(rows[1:], 22, prior, 13)

    def test_report(self):
        h = json.loads(bridge.REPORT.read_text())
        bridge.verify_summary(h)
        for name in ("through", "steps_per_leg", "start_width", "required_at_100m",
                     "digits", "remaining", "surplus", "max_agreement"):
            edited = deepcopy(h)
            edited[name] += 1
            with self.subTest(field=name), self.assertRaises(ValueError):
                bridge.verify_summary(edited)
        for field in ("growth_sha256", "mismatch_sha256"):
            with self.subTest(field=field), self.assertRaises(ValueError):
                bridge.verify_summary({**h, field: "bad digest"})
        h["segments"][0][-2] = h["segments"][-1][-2]
        with self.assertRaises(ValueError):
            bridge.verify_summary(h)

    def test_transfer_to_checkpoint(self):
        h = json.loads(bridge.REPORT.read_text())
        later = json.loads(bridge.cp.REPORT.read_text())
        bridge.verify_summary(h)
        bridge.cp.verify_summary(later)
        self.assertEqual(h["through"], later["start"])
        self.assertEqual(h["digits"], later["start_width"])
        self.assertEqual(h["integer_sha256"], later["source_sha256"])
        self.assertEqual(h["remaining"]-later["depth"], 200_073)
        self.assertEqual(later["through"]-h["start"], 138_000_000)
        self.assertEqual(sum(row[5] for row in h["segments"]), 68_513_149_900)


if __name__ == "__main__":
    unittest.main()
