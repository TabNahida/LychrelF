"""Link the non-overlapping base catalogue to the proof batches and finite searches."""
from fractions import Fraction
from hashlib import sha256
from itertools import product
import json
from pathlib import Path
import unittest

from scripts import block_seed, nine_word as nine, paired_seeds as paired
from scripts import switch_codes as switch, word_returns as returns
from scripts.quinary_codes import numbers
from scripts.return_seeds import step

ROOT = Path(__file__).resolve().parents[1]


def read(name):
    return json.loads((ROOT/"results"/(name+".json")).read_bytes())


class WordGrowthTests(unittest.TestCase):
    def test_distinct_bases_and_dual_kernel_coverage(self):
        batch = read("paired_seeds")
        records = read("paired_lean")
        self.assertEqual(sha256(paired.REPORT.read_bytes()).hexdigest(), records["digit_index_sha256"])
        for name, digest in records["inputs"].items():
            self.assertEqual(sha256((ROOT/name).read_bytes()).hexdigest(), digest)
        bases = {r["base"] for r in batch["entries"]}
        self.assertEqual((len(bases), len(batch["entries"])), (138, 139))
        self.assertEqual(sum(r["length"] for r in batch["entries"]), 3686531)
        certified = []
        self.assertEqual(records["modules"]["PairedExamples"]["wrong_proof_rejected_by_both"],
                         "Catalogue.base77")
        for r in records["modules"].values():
            self.assertEqual(r["kernel_replay"], ["leanchecker", "nanoda_bin"])
            self.assertGreater(r["declarations_checked"], 0)
            certified.extend(r["bases"])
        self.assertCountEqual(certified, bases)
        self.assertEqual(bases, {job[0] for job in paired.targets()})
        block = read("block_seed")
        self.assertEqual((block["base"], block["digits"]), (4073906, 1583958))
        self.assertEqual(block["kernel_replay"], ["leanchecker", "nanoda_bin"])
        self.assertEqual(block["input_sha256"], sha256(block_seed.DIGITS.read_bytes()).hexdigest())
        self.assertEqual(block["checker_sha256"], sha256((ROOT/"formal/BlockReverse.lean").read_bytes()).hexdigest())
        bases.update((block["base"], read("quinary")["base"]))
        for name in ("ordinary_catalog", "return_seeds", "single_seeds", "nine_seeds"):
            bases.update(row["base"] for row in read(name)["entries"])
        self.assertEqual((len(bases), sum(b % 2 for b in bases)), (410, 121))
        self.assertNotIn(10, bases)

    def test_switch_code_for_power_bases(self):
        data = read("switch_codes")
        self.assertEqual(len(data["entries"]), 178)
        self.assertEqual(len({r["base"] for r in data["entries"]}), 148)
        for m in (1, 2, 5, 12):
            rows = switch.rows(*switch.power(m))
            switch.literal_tests(rows)
            codes = [code for n in range(5) for code in product((0, 1), repeat=n)]
            words = [rows[0].word(code) for code in codes]
            self.assertEqual(len(set(words)), len(codes))
            for code, word in zip(codes, words):
                self.assertNotEqual(word, word[::-1])
                self.assertEqual(step(2**m, word), rows[1].word(code))
        self.assertEqual(numbers(96, 5)[-1], 267347509271)

    def test_nine_generating_series_and_actual_steps(self):
        data = read("nine_word")
        counts = data["counts"]
        series = counts["generating_function"]
        p, q = series["numerator"], series["denominator"]
        self.assertEqual(q[0], 1)
        a = []
        for i in range(1001):
            a.append((p[i] if i < len(p) else 0)
                     - sum(y*a[i-j] for j, y in enumerate(q[1:i+1], 1)))
        self.assertEqual(a[500], 394408042824)
        self.assertEqual({d: a[int(d)//2] for d in counts["sample"]}, counts["sample"])
        self.assertTrue(all(a[i] >= 2**((i-60)//12) for i in range(60, len(a))))
        rows = data["binary"]
        for code in ("", "10", "001011"):
            first = x = nine.make(rows[0], code, 2)
            for row in rows:
                self.assertEqual(x, nine.make(row, code, 2))
                self.assertNotEqual(x, x[::-1])
                x = nine.step(x)
            self.assertEqual(x, nine.make(rows[0], code, 3))
            self.assertEqual(len(x), len(first)+4)

    def test_counts_and_period_scopes(self):
        data = read("word_returns")
        self.assertEqual(data["binary"], returns.binary())
        census = {r["period"]: r["bases"] for r in data["census"]}
        self.assertEqual(len(census[4]), 165)
        self.assertEqual(census[5], [1634662, 1965246])
        self.assertEqual(census[7], [295])
        fields = ("schedule", "minimum", "maximum", "trees", "tree_cuts", "residual",
                  "triple_cuts", "first_search", "audit_search")
        lines = [" ".join(str(row[f]) for f in fields) for row in data["residual_search"]]
        self.assertEqual(returns.summarize("\n".join(lines)), data)
        with self.assertRaises(ValueError):
            returns.summarize("\n".join(lines[1:]))
        bounds = {r["base"]: (r["through"], r["attainable"]) for r in read("word_exterior")["bases"]}
        self.assertEqual([bounds[b] for b in (3, 5, 6, 9)], [(29, [20]), (21, []), (11, []), (11, [10])])
        sieve = read("neutral_sieve")
        union = sieve["neutral"]+sieve["uniform"]-sieve["intersection"]
        self.assertEqual(union, sieve["union"])
        self.assertEqual(Fraction(union, sieve["modulus"]), Fraction(596042189, 7549747200))
