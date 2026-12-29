import copy
import json
import unittest

from scripts import decimal_replay as replay

d = replay.orbit


class FullDigitReplay(unittest.TestCase):
    def test_small_contiguous(self):
        # At step six a shared boundary has matching outer digits.
        stages = [1, 5, 6, 9, 215, 516, 700]
        segments, joined = replay.join(
            lambda j, x, k: d.direct(x, k), stages, "196", [9, 700])
        self.assertEqual(joined[9], d.direct("196", 9))
        self.assertEqual(joined[700], d.direct("196", 700))
        word = joined[700].splitlines()[-1][5:]
        self.assertEqual(segments[-1]["integer_sha256"], d.digest(word))
        self.assertEqual(d.direct("196", 6).splitlines()[3][-1], "B")

    def test_native_split(self):
        def literal(j, word, steps):
            return replay.run("decimal_orbit", word, steps)

        _, transcript = replay.join(literal, [6, 17, 501, 1207], checkpoints=(1207,))
        self.assertEqual(transcript[1207], d.direct("196", 1207))

    def test_breaks(self):
        z = d.direct("196", 6)
        w = z.splitlines()[-1][5:]
        good = d.direct(w, 6)
        cases = [
            good.replace("first B", "first A"),
            good.replace("hits\n", "hits 4\n"),
            good.replace("last ", "last 1"),
            good.replace("mismatch ", "mismatch 0 "),
        ]
        for broken in cases:
            with self.assertRaises(ValueError):
                replay.join(lambda j, a, k: (z, broken)[j], [6, 12])
        for stops in ([6, 6], [6, 2], [6]):
            with self.assertRaises(ValueError):
                replay.join(lambda j, a, k: z, stops, checkpoints=(12,))

    def test_record(self):
        report = json.loads(replay.REPORT.read_text())
        replay.validate(report)
        self.assertEqual(len(report["segments"]), 39)
        self.assertEqual(report["segments"][13]["start"], 26_000_000)
        self.assertEqual(report["segments"][13]["stop"], 50_000_000)
        self.assertEqual(report["segments"][-1]["width"], 41_388_546)
        for field, value in (("start", 25_999_999), ("stop", 50_000_001),
                             ("integer_sha256", "0"*64), ("width", 1)):
            altered = copy.deepcopy(report)
            altered["segments"][13][field] = value
            with self.assertRaises(ValueError):
                replay.validate(altered)


if __name__ == "__main__":
    unittest.main()
