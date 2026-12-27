"""Affine test, path reconstruction, symbolic graph and a direct native sweep."""
import json
import subprocess
import unittest

from scripts import slow_returns as slow
from scripts import slow_graph as graph

ENGINE = slow.ROOT/"build/native/slow_returns"


class SlowTests(unittest.TestCase):
    def test_fixed_graph_and_all_radices(self):
        result = slow.survey()
        self.assertEqual(json.loads(json.dumps(result)), json.loads(slow.REPORT.read_text()))
        self.assertEqual((result["inputs"], result["hits"]), (5636844984, 1737))
        for key, answer in (("binary", 188170859894563508164884),
                            ("other", 142792925317411823944)):
            series = result[key]["series"]
            self.assertEqual(series["counts"][5], answer)
            self.assertEqual(series["new_orbits"][0], 1)
        proof = json.loads(slow.LEAN.read_text())
        self.assertEqual(proof["kernel_replay"], ["leanchecker", "nanoda_bin"])
        self.assertEqual(proof["wrong_proof_rejected_by_both"], "Slow.grow")
        for name in slow.KEYS:
            self.assertIn("theorem "+name+" :", proof["statements"])

    def test_both_directions(self):
        for r in (1, 2, 3, 7, 37):
            b = 1 << r
            s, e, c = graph.concrete(min(b, 4))
            if r > 2:
                s = [graph.lift(x, b) for x in s]
            self.assertEqual(list(slow.generate(r, 7, (s, e, c))),
                             [(1, 0, b-1, b-2, b-1, 0, 0)])
            prev = set()
            for d in range(4, 19):
                starts, following, new = set(), set(), set()
                for path in graph.paths(e, c, d):
                    x = graph.encode(s, path)
                    self.assertNotIn(x, starts)
                    starts.add(x)
                    if path[1]:
                        new.add(x)
                    y = slow.sample(r, x, 1)
                    self.assertEqual(y, graph.encode(s, (0,)+path))
                    following.add(y)
                    for h in (1, 2, 5):
                        target = slow.pad(b, x, h)
                        self.assertEqual(slow.sample(r, x, 2*h), target)
                        p = b**h
                        self.assertEqual(slow.numeric(b, target),
                                         p*slow.numeric(b, x)+(b+1)*b**(d-2)*p*(p-1))
                self.assertEqual(prev, starts-new)
                self.assertEqual(len(starts), len(following))
                prev = following

    def test_corrupt_graph(self):
        s, e, c = graph.concrete(4)
        with self.assertRaises(ValueError):
            graph.universal(s, e, [0]+c)
        with self.assertRaises(ValueError):
            graph.universal(s, e[1:]+e[:1], c)
        with self.assertRaises(ValueError):
            graph.concrete(6)
        with self.assertRaises(ValueError):
            list(slow.generate(3, 8, graph.concrete(2)))

    @unittest.skipUnless(ENGINE.is_file(), "build slow_returns for native checks")
    def test_native(self):
        for r, hi in [(1, 18), (2, 9), (3, 7)]:
            job = r, hi, 7
            report = subprocess.check_output([ENGINE], text=True, input=f"{r} {hi} 7\n")
            self.assertEqual(report, slow.expected(job, graph.concrete(min(1 << r, 4)))[0])
        for request in ("0 7 2", "6 25 1", "1 30 0", "2 19 4", "3 4"):
            result = subprocess.run([ENGINE], text=True, input=request, capture_output=True)
            self.assertNotEqual(result.returncode, 0)
