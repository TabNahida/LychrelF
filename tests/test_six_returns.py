"""Six-step search coverage, symbolic identities and negative controls."""
from copy import deepcopy
from hashlib import sha256
import json
from pathlib import Path
import subprocess
import tempfile
import unittest

from scripts import six_examples, six_returns, triple197, triple_paths, triple_spectrum

ROOT = Path(__file__).resolve().parents[1]
BIN = ROOT / "build/native"


def value(b, seq):
    n = 0
    for x in seq:
        n = b*n+x
    return n


def advance(b, digits):
    n, rev = value(b, digits), value(b, reversed(digits))
    if n == rev:
        raise AssertionError("palindrome")
    buf = []
    x = n+rev
    while x:
        x, d = divmod(x, b)
        buf.append(d)
    return tuple(reversed(buf))


class SixTests(unittest.TestCase):
    def test_all_seventeen_returns(self):
        seeds = six_examples.read()
        rows = six_examples.verify(seeds)
        self.assertEqual(len(rows), 17)
        for seed, job in zip(seeds, six_examples.JOBS, strict=True):
            b, bits, d, *_ = job
            g = bits.count("1")
            if job in six_examples.PAIRED:
                w = job[4]
                a = int(d[-1])*(b-1)

                def start(k):
                    return seed[:w]+(a,)*k+seed[w:-w]+(b-1-a,)*k+seed[-w:]
            else:
                w = len(seed)//2

                def start(k):
                    return seed[:w]+(d,)*(g*k)+seed[w:]

            for k in (0, 1, 7, 28):
                y = start(k)
                self.assertEqual(len(y), len(seed)+g*k)
                for bit in bits:
                    z = advance(b, y)
                    self.assertEqual(len(z)-len(y), int(bit))
                    y = z
                self.assertEqual(y, start(k+1))

    def test_both_exports(self):
        for module in (triple197, six_examples):
            report = json.loads(module.LEAN.read_text())
            for path, digest in report["inputs"].items():
                self.assertEqual(sha256((ROOT/path).read_bytes()).hexdigest(), digest)
            self.assertEqual(report["kernel_replay"], ["leanchecker", "nanoda_bin"])
            self.assertGreater(report["declarations_checked"], 2000)
            names = module.NAMES if module == six_examples else module.KEYS
            self.assertEqual(report["theorems"], module.CHECKS+names)

    def test_census_and_incomplete_results(self):
        saved = json.loads(six_returns.REPORT.read_text())
        six_returns.verify(saved)
        rows = saved["alternating"]
        self.assertEqual([r["pending"] for r in rows], [358, 87, 15, 0])
        self.assertEqual(sum(len(a) for a in saved["by_growth"].values()), 17)
        self.assertEqual(set(saved["by_growth"]["2"]) & set(saved["by_growth"]["3"]), {4})
        with self.assertRaises(ValueError):
            six_returns.validate_growth(rows[:-1], saved["through"])
        broken = deepcopy(saved["neutral"])
        broken["totals"]["010101"]["closed"] += 1
        with self.assertRaises(ValueError):
            six_returns.validate_neutral(broken, saved["through"])
        with self.assertRaises(ValueError):
            six_returns.stage([("interval", "in", 13, 13, 20)],
                              ["R interval in 13 13 20 1 2 0 0 0 0 0 0 1 0 0\n"])

    def test_affine_carry_patterns(self):
        self.assertEqual(triple_spectrum.verify(), (510, 200, 486))
        for n, amount in ((9, 18), (49, 18), (147, 0), (196, 18),
                          (441, 36), (1323, 114), (3969, 510)):
            self.assertEqual(triple_spectrum.count(n), amount)
            self.assertEqual(triple_spectrum.count(n+3969*10**100), amount)

    def test_triple_words(self):
        seeds = triple197.read()
        record, families = triple197.data(seeds)
        self.assertEqual(triple197.source(seeds, families), triple197.SOURCE.read_text())
        self.assertEqual(record, json.loads(triple197.REPORT.read_text()))
        for seed, rows in zip(seeds, families, strict=True):
            for k in (0, 1, 2, 19):
                x, u, y = rows[0]
                z = x+u*k+y
                for left, block, right in rows:
                    self.assertEqual(z, left+block*k+right)
                    z = advance(197, z)
                self.assertEqual(z, x+u*(k+1)+y)
        bad = list(seeds[0])
        bad[260] += 1
        with self.assertRaises(ValueError):
            triple197.certify(tuple(bad))

    def test_coefficient_certificate_and_edge_corruption(self):
        raw = triple_paths.GRAPH.read_text()
        saved = json.loads(triple_paths.REPORT.read_text())
        self.assertEqual(json.loads(json.dumps(triple_paths.verify(raw))), saved)
        self.assertEqual(saved["zero_layer"], 521)
        self.assertEqual(triple_paths.orbits(517), 0)
        self.assertEqual(triple_paths.orbits(518), 1)
        self.assertEqual(triple_paths.orbits(3000), 416021)
        self.assertEqual(saved["including_single_runs"]["3000"], 3432428)
        _, cuts, graph, terms = triple_paths.parse(raw)
        node, x, y = graph[0][0]
        graph[0][0] = (node, x+1, y)
        with self.assertRaises(ValueError):
            triple_paths.verify_graph(cuts, graph, terms)

    @unittest.skipUnless((BIN/"six_growth").exists(), "xmake build six_growth first")
    def test_native_limit_and_cache(self):
        with tempfile.TemporaryDirectory() as tmp:
            args = ("interval", "both", 197, 197, 2)
            cache = Path(tmp)
            output = six_returns.native(BIN/"six_growth", args, cache)
            self.assertTrue(output.startswith("? 197\n"))
            path, = cache.rglob("*.txt")
            path.write_text("bad\nH 197\n")
            self.assertEqual(six_returns.native(BIN/"six_growth", args, cache), output)
            self.assertEqual(six_returns.native(BIN/"six_growth", args, cache), output)
        for mode in ("packed", "interval"):
            text = six_returns.native(BIN/"six_growth", (mode, "in", 197, 197, 200000))
            self.assertTrue(text.startswith("H 197\n"))

    @unittest.skipUnless(all((BIN/name).exists() for name in
                             ("return_search", "six_growth", "six_neutral", "word_exterior")),
                         "build the six-step search targets first")
    def test_fresh_census_through_1000(self):
        result = six_returns.search(BIN, 1000, 2)
        self.assertEqual(result["bases"], [4, 11, 17, 77, 197, 668])
        self.assertEqual(result["by_growth"]["3"], [4, 197])

    @unittest.skipUnless((BIN/"triple197").exists(), "xmake build triple197 first")
    def test_reproduce_graph(self):
        raw = subprocess.check_output([BIN/"triple197"], text=True)
        self.assertEqual(raw, triple_paths.GRAPH.read_text())
