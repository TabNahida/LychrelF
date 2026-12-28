"""Checks independent of CUDA for the 53-step classification."""
from collections import defaultdict
from hashlib import sha256
from itertools import combinations
import json
import unittest

from scripts import decimal_identify as d


class Identify(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.report = json.loads(d.REPORT.read_text())
        cls.table = {tuple(q): i for i, *q in cls.report["entries"]}

    def test_scan(self):
        text = d.DATA.read_text()
        self.assertEqual(sha256(text.encode()).hexdigest(), self.report["data_sha256"])
        self.assertEqual([s["upper"] for s in d.census(text)], [170, 428, 2654])
        for damaged in (text[:-4], text.replace("2653 31", "2653 32"),
                        text.replace("R 9 5", "R 9 6"), text+"\n"):
            with self.assertRaises(ValueError):
                d.census(damaged)

    def test_periods(self):
        heads, bits = defaultdict(set), "".join(d.PATTERNS)
        for q, i in self.table.items():
            heads[i].add(q[0])
        self.assertEqual(len(d.TURN), len(heads))
        self.assertEqual(set(d.TURN), set(range(178)))
        self.assertTrue(all(len(s) == 1 for s in heads.values()))
        at = 0
        cycles = set()
        for word in d.PATTERNS:
            for j in range(len(word)):
                u = at+j
                self.assertEqual(d.TURN[u], at+(j+1) % len(word))
                self.assertEqual(bits[u], word[j])
                signature = (d.rotation(word, j)*107)[:107]
                self.assertNotIn(signature, cycles)
                cycles.add(signature)
            at += len(word)
        for i, word, p, _ in d.SPECIAL:
            cut, path = d.first(word*(p//len(word)))
            self.assertEqual([v >= 4 for v in cut], list(map(int, word))*(p//len(word)))
            for j, val in enumerate(path):
                self.assertEqual(heads[i+j % len(word)], {val})

    def test_short_by_blocks(self):
        # Start at the independently certified 3-sum table. Extend it with
        # plain block addition, keeping leading zeros in the lower block.
        src = json.loads(d.phase.REPORT.read_text())["triples"]
        graph = {}
        for i, *q in src:
            for v in range(19):
                t = (*q, v)
                h = sum(a*10**(3-j) for j, a in enumerate(t))
                l = sum(a*10**j for j, a in enumerate(t))
                low = str(l % 10000).zfill(4)[::-1]
                dest = set()
                for c in (0, 1):
                    if (h+c >= 10000) == d.phase.RISE[i]:
                        r = tuple(int(a)+int(b) for a, b in zip(str(h+c)[:4], low))
                        dest.add((d.TURN[i], *r))
                graph[(i, *t)] = dest
        keep = set(graph)
        while True:
            edges = [(u, v) for u in keep for v in graph[u] if v in keep]
            nxt = {u for u, _ in edges} & {v for _, v in edges}
            if nxt == keep:
                break
            keep = nxt
        self.assertEqual(keep, {(i, *q) for q, i in self.table.items() if i < 17})

    def test_longest_collisions(self):
        self.assertEqual(len(self.table), len(self.report["entries"]))
        self.assertEqual(len(self.table), 713)
        for k, want in enumerate((35, 19, 3, 0), 1):
            allowed = defaultdict(set)
            for q, i in self.table.items():
                allowed[i].add(q[:k])
            best = 0
            for i, j in combinations(range(178), 2):
                n = 0
                while allowed[i] & allowed[j]:
                    i, j = d.TURN[i], d.TURN[j]
                    n += 1
                    self.assertLessEqual(n, want)
                best = max(best, n)
            self.assertEqual(best, want)
        self.assertEqual(d.observations(self.table), self.report["observations"])

    def test_fixed_spacing(self):
        special = {q: i for q, i in self.table.items() if 17 <= i < 123}
        self.assertEqual(d.observations(special), self.report["at_53"])
        self.assertEqual([v["sufficient"] for v in self.report["at_53"]], [18, 9, 4, 1])

    def test_lower_and_proofs(self):
        records = d.examples()
        self.assertEqual([w.width for _, _, w in records], [2677, 2679, 2654])
        self.assertEqual([w.pattern.count("1") for _, _, w in records], [21, 23, 23])
        self.assertEqual(sha256(d.SEEDS.read_bytes()).hexdigest(), self.report["seeds_sha256"])
        data = d.lower_bounds(self.table, records, [36, 20, 4, 1], [18, 9, 4, 1])
        self.assertEqual(json.loads(json.dumps(data)), self.report["examples"])
        self.assertEqual([v["sums"] for v in data["literal"]], [(13, 0, 15, 6), (13, 0, 15, 12)])
        source, names = d.source(records)
        self.assertEqual(d.LEAN.read_text(), source)
        proof = json.loads(d.PROOF.read_text())
        self.assertEqual(proof["theorems"], names)
        self.assertEqual(proof["wrong_proof_rejected_by_both"], names[0])
        for name, expected in proof["inputs"].items():
            self.assertEqual(sha256((d.ROOT/name).read_bytes()).hexdigest(), expected)


if __name__ == "__main__":
    unittest.main()
