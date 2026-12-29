"""Independent checks of the long 53-step returns, including the empty cut."""
from dataclasses import replace
from hashlib import sha256
import json
import unittest

from scripts import decimal_splices as s


def direct(word):
    x = word
    for _ in range(s.PERIOD):
        x = str(int(x)+int(x[::-1]))
    return x


class SpliceTest(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.frames = s.endpoints()

    def test_small_census(self):
        # Include every actual two-digit string. Form a dictionary only
        # after literal addition so a wrong grouping cannot go unnoticed.
        limit = 3
        expected = {}
        for d in range(1, limit+1):
            for t, ref in enumerate(self.frames):
                a, b = ref[:d], ref[-d:]
                for m in range(3):
                    for n in range(10**m):
                        middle = str(n).zfill(m) if m else ""
                        key = (d, t, m, sum(map(int, middle)))
                        x = a+middle+b
                        y = direct(x)
                        self.assertEqual(expected.setdefault(key, y), y)
        rows = set()
        for (d, t, m, q), y in expected.items():
            frame = self.frames[t]
            if all(int(frame[i])+int(frame[-1-i]) == int(y[i])+int(y[-1-i]) for i in range(d)):
                same = frame[:d]+frame[-d:] == y[:d]+y[-d:]
                rows.add((d, t, m, q, int(same), y[d:-d]))
        text = s.db.run("decimal_splices", limit, 0, 2, source=s.large.DIGITS)
        self.assertEqual(set(s.read(text, limit)), rows)
        self.assertEqual(text, s.db.run("decimal_splices", limit, 0, 2, "--whole",
                                        source=s.large.DIGITS))
        with self.assertRaises(ValueError):
            list(s.read(text.replace("F ", "F 0 ", 1), limit))
        with self.assertRaises(ValueError):
            list(s.read(text.rsplit("D", 1)[0], limit))

    def test_replay_and_uniqueness(self):
        text = s.SOURCE.read_text()
        data = json.loads(s.REPORT.read_text())
        self.assertEqual(s.rounds.filehash(text), data["rows_sha256"])
        # Sort by actual length and de-duplicate using complete words.
        buckets = {}
        for d, t, m, q, f, z in s.read(text):
            buckets.setdefault(2*d+m, []).append((d, t, m, q, f))
        count = same = 0
        for group in buckets.values():
            a, b = set(), set()
            for d, t, m, q, f in group:
                ref = self.frames[t]
                for middle in s.centres(m, q):
                    word = ref[:d]+middle+ref[-d:]
                    a.add(word)
                    if f:
                        b.add(word)
            count += len(a)
            same += len(b)
        self.assertEqual((count, same), (9263, 8654))
        self.assertEqual((count, same), (data["distinct_inputs_with_sums"],
                                         data["distinct_inputs_with_digits"]))
        for m, row in enumerate(data["counts"]):
            self.assertEqual(row["tested"], s.CHOICES[m]*s.PERIOD*s.DEPTH)
            self.assertEqual(row["same_digits_twice"], 0)
            self.assertEqual(row["min_second_sum_loss_above_two"], (5, 3, 2)[m])

    def test_central_insertion(self):
        w = s.central.WITNESS
        seed = w.digits.read_text().strip()
        d = w.width
        self.assertEqual(seed, self.frames[6][:d]+self.frames[6][-d:])
        y, _ = w.record(seed)
        self.assertEqual(y, seed[:d]+s.central.INSERTION+seed[-d:])
        self.assertEqual(w.lean.read_text(), w.source(seed))
        with self.assertRaises(ValueError):
            replace(w, insertion=w.insertion[::-1]).record(seed)
        row = (d, 6, 0, 0, 1, w.insertion)
        self.assertEqual(s.audit(self.frames[6], row)[1:], (-9, -9))

    def test_independent_exports(self):
        for w in (s.central.WITNESS, s.large.WITNESS, s.rounds.latest.WITNESS):
            data = json.loads(w.report.read_text())
            self.assertEqual(w.names, data["theorems"])
            self.assertEqual(data["kernel_replay"], ["leanchecker", "nanoda_bin"])
            self.assertGreater(data["declarations_checked"], 2900)
            self.assertEqual(len(bytes.fromhex(data["export_sha256"])), 32)
            for path in (w.digits, w.lean):
                self.assertIn(str(path.relative_to(s.ROOT)), data["inputs"])
            for name, digest in data["inputs"].items():
                self.assertEqual(sha256((s.ROOT/name).read_bytes()).hexdigest(), digest)

    def test_record(self):
        w = s.rounds.latest.WITNESS
        x = w.digits.read_text().strip()
        y, _ = w.record(x)
        self.assertEqual((x[w.width:-w.width], y[w.width:-w.width]),
                         ("8159285829608", "9336886646583669890664746466886340"))
        self.assertEqual(w.lean.read_text(), w.source(x))
        self.assertEqual(int(x[2])+int(x[-3]), 13)
        report = json.loads(s.rounds.RECORD_REPORT.read_text())
        self.assertEqual(report["digits"], s.db.digest(w.digits))
        self.assertEqual(report["growth"], w.pattern)
        self.assertEqual((report["rounds"], report["steps"], report["last_width"]),
                         (7000, 371000, 258457))
        self.assertTrue(report["no_palindrome"])
        self.assertEqual(report["family"]["steps"], 296022)
        self.assertEqual(report["family"]["final_depth"], 7)
        for entry in report["splits"]:
            self.assertEqual(entry, s.rounds.split_counts(x, entry["fixed"], w.width))
        self.assertEqual(report["splits"][1]["power"], 30110)
        samples = {r["round"]: r for r in report["checks"]}
        for depth, n, g in ((50000, 537, 514), (40000, 1602, 1533),
                            (21145, 3599, 3442), (10000, 4785, 4576), (1000, 5740, 5484)):
            self.assertGreaterEqual(samples[n]["minimum"], depth)
            self.assertLess(samples[n+1]["minimum"], depth)
            self.assertGreaterEqual(samples[g]["guaranteed"], depth)
            self.assertLess(samples[g+1]["guaranteed"], depth)
        self.assertEqual([samples[n]["sums"] for n in (5843, 5844, 5845)], [1, 1, 0])
        self.assertEqual([samples[n]["minimum"] for n in (5843, 5844)], [1, 0])

    def test_long(self):
        w = s.large.WITNESS
        x = self.frames[0]
        y, _ = w.record(x)
        self.assertEqual(w.lean.read_text(), w.source(x))
        self.assertEqual(w.first_difference, "0666")
        self.assertEqual((x[w.width:-w.width], y[w.width:-w.width]),
                         ("000256", "614128331657626856023930316"))
        report = json.loads(s.rounds.LONG_REPORT.read_text())
        self.assertEqual(report["steps"], 318000)
        self.assertEqual(report["family"]["steps"], 269054)
        for entry in report["splits"]:
            self.assertEqual(entry, s.rounds.split_counts(x, entry["fixed"], w.width))
        self.assertEqual(sum(report["splits"][0]["factors"]), 50036)
        self.assertEqual(report["splits"][1]["power"], 27406)
        samples = {r["round"]: r for r in report["checks"]}
        self.assertEqual([samples[k]["minimum"] for k in (1, 1000, 4255, 4256, 5313, 5314)],
                         [50036, 40620, 10002, 9993, 4, 0])
        self.assertEqual([samples[k]["guaranteed"] for k in (1, 2933, 2934, 4067, 4068)],
                         [50025, 21153, 21140, 10002, 9993])

    def test_phase_boundary(self):
        anchor = [2, 1, 15, 4, 0, 11, 7, 10, 8, 17, 5, 6, 4, 3, 10, 8]
        def trace(word, depth):
            self.assertEqual(s.rounds.guard.orbit.prefix(word, depth), anchor[:depth])
            out = []
            for _ in range(57):
                out.append(tuple(s.rounds.guard.orbit.prefix(word, 3)))
                word = str(int(word)+int(word[::-1]))
            return out

        a = trace("118205354933214922328454602701", 14)
        b = trace("11820535493321544522328454602701", 16)
        self.assertNotEqual(a[0], a[53])
        self.assertEqual(len(set(b[:53])), 53)
        self.assertEqual(b[:3], b[53:56])
        self.assertNotEqual(b[3], b[56])
        self.assertEqual([s.rounds.guard.orbit.prefix(x, 3) for x in self.frames],
                         [list(v) for v in b[:53]])


if __name__ == "__main__":
    unittest.main()
