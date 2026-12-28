import json
import unittest

from scripts import decimal_copy as a


class DecimalCopy(unittest.TestCase):
    def test_small(self):
        with a.TemporaryDirectory() as folder:
            self.assertEqual(a.controls(a.Path(folder)), 6)

    def test_public(self):
        data = json.loads(a.REPORT.read_text())
        orbits = json.loads(a.orbit.REPORT.read_text())["trajectories"]
        for row, rec in zip(data, orbits, strict=True):
            self.assertEqual(row["steps"], rec["steps"])
            self.assertEqual(row["growth_sha256"], rec["growth_sha256"])
            q, table = a.table(rec["initial_digits"]+rec["final_digits"])
            self.assertEqual(list(q), row["end_sums"])
            self.assertEqual(a.sha256(table).hexdigest(), row["prices_sha256"])
            self.assertEqual(row["universal_196"], (3*rec["steps"]+7)//5)
            self.assertEqual([b["pairs"] for b in row["bounds"]], [3, 4, 5])
            n = row["steps"]
            for entry in row["bounds"]:
                k, d, c = (entry[key] for key in ("pairs", "zeros", "correction"))
                self.assertEqual(entry, a.record(rec, k, (n, d, c)))
                self.assertGreaterEqual((3*n+c)//5, d)
                self.assertLessEqual((3*n+c)//5, row["universal_196"])
        self.assertEqual([row["bounds"][-1]["zeros"] for row in data], [537895, 5376822])
        self.assertEqual([row["bounds"][-1]["correction"] for row in data], [-310516, -3115883])

    def test_failures(self):
        with a.TemporaryDirectory() as folder:
            history = a.Path(folder)/"history"
            costs = a.Path(folder)/"costs"
            history.write_text("growth 0110101\n")
            costs.write_bytes(bytes(6859))
            for k, w in ((2, 3), (6, 7), (4, -3), (3, 9)):
                with self.assertRaises(ValueError):
                    a.solve(k, history, costs, w)
            for raw in (bytes(6858), bytes(6860), bytes([6])+bytes(6858), bytes([11])*6859):
                costs.write_bytes(raw)
                with self.assertRaises(ValueError):
                    a.solve(3, history, costs)
            costs.write_bytes(bytes(6859))
            for s in ("growth 1102", "first 0", "growth "):
                history.write_text(s)
                with self.assertRaises(ValueError):
                    a.solve(3, history, costs)
