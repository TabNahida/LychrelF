import json
import os
from pathlib import Path
from tempfile import TemporaryDirectory
import unittest
from unittest.mock import patch

from scripts import decimal_fifth as f

db = f.dl.db


class DecimalFifth(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.report = json.loads(f.REPORT.read_text())
        cls.best, = cls.report["minima"]
        cls.frames = cls.report["frames"]["12"]

    def test_examples_and_counts(self):
        rows = []
        for i, word, center, count in self.best["cases"]:
            digits = (f.dl.ALPHABET.index(c) for c in reversed(word))
            value = int(center)
            for q in digits:
                value = value*19+q
            rows.append((25, i, value, 5))
        self.assertEqual(f.summary(rows, self.frames), self.best)
        self.assertEqual((len(rows), self.best["starts"]), (591, 329455106538))
        self.assertEqual(self.best["duration"], {"60":354, "61":166, "62":47, "63":24})
        for bad in ([], rows+rows[:1], [(25, 0, 0, 6)]):
            with self.assertRaises(ValueError):
                f.summary(bad, self.frames)
        for v, n in zip(self.report["filters"], (3037812, 15499358), strict=True):
            self.assertEqual(sum(v["prefixes"]), n)
            k = v["depth"]
            for m, t in zip((23, 24, 25), v["trials"], strict=True):
                self.assertEqual(n*19**(m//2-k)*(10 if m%2 else 1), t)
                self.assertEqual(v["survivors"][str(m)][3], 591 if m==25 else 0)

    def test_proofs(self):
        files, keys = f.programs(self.report)
        self.assertTrue(keys)
        self.assertEqual(files["DecimalFifth"], (f.ROOT/"formal/DecimalFifth.lean").read_text())
        replay = json.loads((f.ROOT/"results/decimal_fifth_lean.json").read_text())
        self.assertEqual(replay["kernel_replay"], ["leanchecker", "nanoda_bin"])
        for path, digest in replay["inputs"].items():
            self.assertEqual(f.neutral.batch.proof_replay.replay.digest(f.ROOT/path), digest)

    def test_reject_bad_filters(self):
        raw = "".join(f"{i} 2 0 18\n" for i in range(12))
        with TemporaryDirectory() as tmp:
            path = Path(tmp)/"prefix"
            path.write_text(raw)
            self.assertEqual(f.count_file(path, 1), [2]*12)
            for bad in (raw[:-1], raw.replace("0 18", "0 19"), raw.replace("0 18", "0 0"),
                        raw.replace("2 0", "3 0"), raw.split("\n", 1)[1]):
                path.write_text(bad)
                with self.assertRaises(ValueError):
                    f.count_file(path, 1)

    @unittest.skipUnless(all((db.ENGINE/x).exists() for x in ("decimal_gate", "audit_decimal_gate")),
                         "build decimal_gate and audit_decimal_gate with xmake")
    def test_two_filters_and_python(self):
        with TemporaryDirectory() as tmp:
            source, stem = Path(tmp)/"source", Path(tmp)/"prefix"
            source.write_text(f.phases())
            rows, _ = f.cap.neutral_graph()
            pairs = [(i, w*5) for i, _, w in rows]
            db.run("decimal_gate", 3, 5, stem, source=source)
            for k, n, expected in f.fixed.filters(pairs, 3):
                actual = Path(str(stem)+str(k))
                self.assertEqual(actual.read_text(), expected)
                self.assertEqual(db.run("audit_decimal_gate", k, 5, source=source), expected)
                self.assertEqual(sum(f.count_file(actual, k)), n)
            source.write_text(source.read_text().replace("0 0 ", "0 1 ", 1))
            with self.assertRaises(ValueError):
                db.run("audit_decimal_gate", 1, 5, source=source)

    def compare_widths(self, gpu):
        with TemporaryDirectory() as tmp, patch.dict(os.environ, OMP_NUM_THREADS="1"):
            source, file = Path(tmp)/"phases", Path(tmp)/"prefix"
            source.write_text(f.phases())
            for m in range(25, 31):
                code = 7506656100054912 if m%2 else 5501408416900330
                for _ in range((m-25)//2):
                    code = 19*code + 9
                q, z = f.fixed.decode(code, m)
                x = f.neutral.seed(self.frames[0], 71, q, z)
                y = x
                for t in range(60):
                    y = str(int(y)+int(y[::-1]))
                    if t%12 == 11:
                        self.assertEqual((y[:71], y[-71:]), (x[:71], x[-71:]))
                k = m//2-1
                a = 0
                for b in q[:k]:
                    a = 19*a+b
                file.write_text(f"0 3 0 {a} {19**k-1}\n")
                for extra in ((), ("--cap", m)):
                    args = (m, m, 5, k, file, *extra)
                    out = db.run("decimal_fixed", *args, source=source)
                    if not extra:
                        self.assertIn(f"F {m} 0 {code} 5\n", out)
                    if gpu:
                        other = db.run("cuda_fixed", *args, source=source)
                        self.assertCountEqual(other.splitlines(), out.splitlines())

    @unittest.skipUnless((db.ENGINE/"decimal_fixed").exists(), "build decimal_fixed with xmake")
    def test_wide_inputs(self):
        self.compare_widths(False)

    @unittest.skipUnless(os.environ.get("LYCHRELF_CUDA") == "1", "set LYCHRELF_CUDA=1")
    def test_gpu(self):
        self.compare_widths(True)


if __name__ == "__main__":
    unittest.main()
