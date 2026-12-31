"""Sharp growth matches, projected gap checks and proof replay."""
import json
import subprocess
import unittest

from scripts import decimal_growing as growing


BIN = growing.ROOT / "build/native"


class GrowingTests(unittest.TestCase):
    def test_witnesses(self):
        rows = json.loads(growing.REPORT.read_text())["schedules"]
        self.assertEqual(len(rows), 7)
        self.assertEqual([r["maximum"] for r in rows], [2, 6, 6, 44, 17, 12, 3])
        self.assertEqual(sum(r.get("nodes", 0) for r in rows), 2496)
        self.assertEqual(sum(r.get("roots", 0) for r in rows), 22)
        for r in rows:
            x = r["start"]
            value = x + int(str(x)[::-1])
            self.assertEqual(str(value), str(value)[::-1])
            self.assertGreaterEqual(value, 10**len(str(x)))
            word, n = r["schedule"], r["maximum"]
            growth = ""
            for _ in range(n+1):
                y = x + int(str(x)[::-1])
                growth += "1" if len(str(x)) < len(str(y)) else "0"
                x = y
            self.assertEqual(growing.common(growth, (word*5)[r["phase"]:]), n)
            score = max(growing.common(growing.dawn.RECORD, (word*20)[j:])
                        for j in range(len(word)))
            self.assertEqual(score, r["late_maximum"])

    def test_spacing(self):
        gaps = json.loads(growing.REPORT.read_text())["gaps"]
        self.assertEqual(len(gaps), 3)
        for row, job in zip(gaps, growing.JOBS):
            cols = row["sufficient_columns"]
            self.assertEqual(tuple(row[k] for k in
                                   ("test", "first_lag", "last_lag", "vertex_limit")), job)
            self.assertEqual(len(cols), job[2]-job[1]+1)
            self.assertLessEqual(row["maximum_vertices"], row["vertex_limit"])
            self.assertLessEqual(max(cols), 18)
            if job[0] == "record":
                self.assertEqual([i+1 for i, d in enumerate(cols[:34]) if d], [33])
                self.assertGreater(min(cols[34:]), 0)
                self.assertEqual(len(row["retained_steps_after_lag"]), 77)
                self.assertTrue(all(0 <= d <= 35 for d in row["retained_steps_after_lag"]))
            else:
                self.assertGreater(min(cols), 0)

    def test_short_and_insufficient_windows(self):
        for name in ("decimal_growing", "audit_decimal_growing"):
            engine = BIN/name
            if not engine.is_file():
                self.skipTest(f"build {name} to check the short windows")
            limited = subprocess.run([str(engine)], input="any 45 1\n", text=True, capture_output=True)
            self.assertNotEqual(limited.returncode, 0)
            self.assertFalse(limited.stdout)
            rows = growing.windows(engine, "any", 1, 40, 50000)
            self.assertTrue(all(1 <= d <= 9 and k == s for s, (d, k, _) in enumerate(rows, 1)))
            record = growing.windows(engine, "record", 32, 35, 5000)
            self.assertEqual([e[0] for e in record], [0, 2, 0, 3])

    def test_forward_proof(self):
        engine = BIN/"decimal_pulse"
        if not engine.is_file():
            self.skipTest("build decimal_pulse for certificate reconstruction")
        self.assertEqual(growing.schedules(engine), json.loads(growing.REPORT.read_text())["schedules"])
        target = "1000101010100"
        data = growing.run(engine, target+"\n")
        with self.assertRaises(ValueError):
            growing.verify_bans(data[:-1], "C", target)
        with self.assertRaises(ValueError):
            growing.verify_bans([data[0].replace("-1", "0", 1), *data[1:]], "C", target)

    def test_exports(self):
        data = json.loads(growing.LEAN.read_text())
        self.assertEqual(data["wrong_proof_rejected_by_both"], growing.KEYS[0])
        self.assertEqual(data["kernel_replay"], ["leanchecker", "nanoda_bin"])
        self.assertEqual(tuple(line.split()[1] for line in data["statements"]
                               if line.startswith("theorem ")), growing.KEYS)


if __name__ == "__main__":
    unittest.main()
