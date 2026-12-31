import json
import os
from pathlib import Path
import subprocess
import sys
from tempfile import TemporaryDirectory
import unittest

from scripts import decimal_bounds as db
from scripts import decimal_hundred as dh


class DecimalBoundsTests(unittest.TestCase):
    def test_end_blocks_including_short_inputs(self):
        for n in (*range(1, 360), 999, 10000, 10001, 900901, 19999999999):
            word = str(n)
            total = str(n+int(word[::-1]))
            for k in range(1, len(word)+4):
                def sums(x):
                    return tuple(int(x[i])+int(x[-i-1]) if i < len(x) else 0 for i in range(k))
                choices = [db.image(sums(word), e) for e in (0, 1)]
                self.assertIn((sums(total), total[:k] == total[::-1][:k]), choices)

    def test_demo_and_counterexamples(self):
        self.assertEqual(db.examples(), json.loads((db.RESULT/"demo.json").read_text())["examples"])
        self.assertEqual(db.small_forest(b"\xff"+bytes([1])*18, 1), (1,))
        for damaged in (b"", b"\xff"+bytes(17), b"\xff"+bytes([2])*18, b"\xff"+bytes(19),
                        b"\xff"+bytes([224])*18, b"\x01"):
            with self.assertRaises(ValueError):
                db.small_forest(damaged, 1)

    def test_preorder_queries(self):
        tree = b"\xff\xff"+bytes(range(19))+bytes(range(30, 47))
        self.assertEqual(db.read_price(tree, (1, 0, 0)), 0)
        self.assertEqual(db.read_price(tree, (1, 8, 0)), 16)
        self.assertEqual(db.read_price(tree, (1,)), 30)
        self.assertEqual(db.read_price(tree, (9,)), 46)
        for data in [b"", b"\xff", b"\xff\xff", b"\xff"*40]:
            with self.assertRaises(ValueError):
                db.read_price(data, (9,))

    def test_proof_metadata(self):
        report = json.loads((db.RESULT/"density.json").read_text())
        self.assertEqual(report["archive"], db.digest(db.XZ))
        self.assertEqual(report["weight"], db.WEIGHT)
        self.assertEqual(11*db.WEIGHT-18, report["intercept"])
        row, = report["levels"]
        self.assertEqual(2*row["leaves"], row["edge_checks"])
        self.assertEqual(18*row["branches"], row["leaves"])
        self.assertEqual(report["196"]["steps"]-report["196"]["price"], report["196"]["offset"])
        forest = json.loads((db.RESULT/"window.json").read_text())
        self.assertEqual([r["bound"] for r in forest["levels"]], [*db.EARLY[:-1], 53, db.WINDOW])
        self.assertEqual(forest["bytes"], sum(r["branches"]*19 for r in forest["levels"]))

    def test_extended_certificate(self):
        sizes = {101: (592303462, 21246618258), 102: (657453432, 23587234448),
                 103: (733790496, 26328431250), 104: (821964657, 29495069694),
                 105: (923446608, 33140960406)}
        self.assertEqual(sorted(sizes), list(range(dh.SPAN+1, dh.LATEST+1)))
        for span, (branches, tests) in sizes.items():
            item = json.loads(dh.report(span).read_text())
            self.assertEqual(item["bytes"], 19*branches)
            self.assertEqual(len(bytes.fromhex(item["sha256"])), 32)
            self.assertEqual(item["from_palindrome"], span)
            levels = item["levels"]
            self.assertEqual([r["bound"] for r in levels], [*db.EARLY[:-1], 53])
            self.assertEqual(sum(r["branches"] for r in levels), branches)
            self.assertEqual(sum(r["edge_checks"] for r in levels), tests)
            table = "".join(" ".join(map(str, row.values()))+"\n" for row in levels)
            table += f"even {span}\n"
            digest = {k: item[k] for k in ("bytes", "sha256")}
            self.assertEqual(dh.parse_reports([table]*2, digest, 12, span), item)
            for pair in ([table, table+" "], [table[:-4]+"1\n"], [table.replace("27 ", "38 ")]):
                with self.assertRaises(ValueError):
                    dh.parse_reports(pair, digest, 12, span)
        with TemporaryDirectory() as folder:
            a, b = Path(folder)/"old", Path(folder)/"next"
            a.write_bytes(b"not the preceding forest")
            with self.assertRaises(ValueError):
                dh.generate(b, 101, a)
            self.assertFalse(b.exists())
            with self.assertRaises(ValueError):
                dh.generate(a, 100, None)
            self.assertEqual(a.read_bytes(), b"not the preceding forest")

    def test_hundred_terms(self):
        data = json.loads(dh.REPORT.read_text())
        levels = data["levels"]
        self.assertEqual([r["bound"] for r in levels], [*db.EARLY[:-1], 53])
        self.assertEqual(data["from_palindrome"], dh.SPAN)
        self.assertEqual(len(levels), dh.VISITS)
        self.assertEqual(data["bytes"], sum(19*r["branches"] for r in levels))
        self.assertEqual(sum(r["edge_checks"] for r in levels), 19_204_148_146)
        self.assertEqual(max(r["depth"] for r in levels), 27)
        # An odd leading sum at a short leaf is ineligible.
        sample = b"\xff"+bytes([0, 1])*9
        self.assertEqual(db.small_forest(sample, 1), (0,))
        self.assertEqual(db.small_forest(sample, 1, even=True), (1,))
        with self.assertRaises(ValueError):
            db.small_forest(sample.replace(b"\0", b"\2"), 1, even=True)

    @unittest.skipUnless(all((db.ENGINE / name).is_file() for name in
                            ("decimal_window", "audit_decimal_window")), "build with xmake")
    def test_native_demo(self):
        with TemporaryDirectory() as work:
            env = dict(os.environ, OMP_NUM_THREADS="2")
            subprocess.run([sys.executable, "-I", "-B", str(db.ROOT/"scripts/decimal_bounds.py"),
                            "--keep", work], env=env, check=True, capture_output=True)
            subprocess.run([sys.executable, "-I", "-B", str(db.ROOT/"scripts/decimal_hundred.py")],
                           env=env, check=True, capture_output=True)
            with self.assertRaises(ValueError):
                db.small_forest((Path(work)/"demo.bin").read_bytes()[:-1], 12)
