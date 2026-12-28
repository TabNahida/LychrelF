import json
import unittest

from scripts import decimal_tails as a


class DecimalTails(unittest.TestCase):
    def test_replay(self):
        for rec in json.loads(a.REPORT.read_text()):
            w = rec["witness"]
            k = w["depth"]
            g, rows, odds = a.exterior(rec["mode"])
            self.assertEqual(odds, rec["first_odd"])
            self.assertEqual(len(w["path"]), k)
            keys = list(g)
            profile = [()]+[keys[j] for j in w["path"]]
            streams = list(zip(*(rows[u, v] for u, v in zip(profile, profile[1:]))))
            self.assertEqual(a.replay(streams, w["phase"]), (w["through"], w["replayed"]))
            self.assertEqual(w["through"], rec["gain"]*(k//rec["period"])
                             + rec["offsets"][k%rec["period"]])
            self.assertEqual(rec["tight"]["period"], rec["period"])
            self.assertEqual(len(rec["prefix"]), rec["start"]-1)
            self.assertEqual(rec["product"]["origins"], 8*(len(g)-1))
            # Interior cut with a much shorter prefix, in all phases.
            for i in range(8):
                t, _ = a.replay([z[:24] for z in streams], i)
                self.assertGreaterEqual(t, rec["prefix"][23])

    def test_counts(self):
        live, finite, core = json.loads(a.REPORT.read_text())
        self.assertEqual([r["witness"]["through"] for r in (live, finite, core)],
                         [914, 912, 1022])
        self.assertEqual(live["offsets"], [34, 40, 42, 48, 54])
        self.assertEqual(finite["offsets"], [32, 40, 42, 42, 50])
        self.assertEqual(sum(r["inputs"] for r in live["counts"])//10**167, 13694)
        self.assertEqual(sum(r["inputs"] for r in core["counts"])//10**166, 42349)
        for r in (live, core):
            g, rows, _ = a.exterior(r["mode"])
            for i in (0, 1):
                self.assertEqual(a.mass(g, rows, i), r["counts"][i])
                small = a.mass(g, rows, i, 12)
                walks = [((), ())]
                for _ in range(12):
                    walks = [(v, p+(sum(rows[u, v][i]),)) for u, p in walks for v in g[u]]
                labels = {p for _, p in walks}
                self.assertEqual(small["sums"], len(labels))
                self.assertEqual(small["inputs"],
                                 sum(a.s.least_and_count(p, True)[2] for p in labels))
                if r is live:
                    self.assertEqual(small["inputs"], a.s.count(i, "inputs", (12,))["counts"][0][1])

    def test_invalid(self):
        with self.assertRaises(ValueError):
            a.replay([[(1, 7)]]*7, 0)
        with self.assertRaises(ValueError):
            a.replay([[(1, 7)]]*8, 8)
        with a.TemporaryDirectory() as folder:
            src = a.Path(folder)/"bad"
            for bad in ("2 0 3", "2 2 5\n2 2\n0 2", "2 2 5\n2 1\n0 1 19 0"):
                src.write_text(bad)
                with self.assertRaises(ValueError):
                    a.db.run("decimal_tails", source=src)
