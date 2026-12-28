from hashlib import sha256
from itertools import islice
import json
import lzma
import os
from pathlib import Path
from tempfile import TemporaryDirectory
import unittest

from scripts import decimal_six as s


class DecimalSix(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.report = json.loads(s.REPORT.read_text())

    def test_counts_and_examples(self):
        a = self.report
        self.assertEqual(a["profiles"], 18*19**5)
        for key in ("histogram","depths","widths","improvements"):
            self.assertEqual(sum(a[key].values()), a["profiles"])
        self.assertEqual(a["improvements"]["0"], 42062847)
        self.assertEqual(a["improvements"]["31"], 20)
        self.assertEqual(len(a["largest_gap"]), 20)
        self.assertEqual(a["slowest"], list(s.SLOW))
        self.assertEqual([a["histogram"][str(i)] for i in range(36,40)], [520,76,52,4])
        self.assertEqual(a["maximum"], 39)
        for w,r in a["examples"].items():
            x,y = s.d.witness(s.d.decode(w),r["middle"],r["first"])
            self.assertEqual((x,y),(r["start"],r["palindrome"]))
        self.assertEqual(s.lookup("100000")["first"], 1)
        for bad in ("000000","J00000","GI71I","GI71IA0"):
            with self.assertRaises(ValueError):
                s.lookup(bad)
        with self.assertRaises(ValueError):
            s.unpack(s.STOP)

    def test_minimum_width(self):
        rows = s.shortest()
        self.assertEqual(rows, self.report["shortest"])
        self.assertEqual(sum(r["starts"] for r in rows), 16769511)
        self.assertEqual(len({r["palindrome"] for r in rows}), 1)
        for r in rows:
            self.assertEqual(r["width"], 18)
            self.assertEqual(len(r["completions"]), 27)

    def test_independent_transitions(self):
        g = self.report["graph"]
        self.assertEqual((len(g["intervals"]), g["steps"], g["roots"]), (113,313,2323))
        self.assertEqual((g["vertices"],g["transitions"]), (524200,1337289))
        for code,t in (("1HE0I0",7),("1ABH0I",15),("100000",1)):
            word = s.d.decode(code)
            roots = s.histories(word,t)
            self.assertEqual(roots, s.q.boundaries(word,t))
            for u in roots:
                self.assertEqual({(v,k) for k,v in s.children(u)}, s.q.strip_pair(u))
        part = s.close([["1HE0I0",7,14]])
        self.assertEqual((part["roots"],part["vertices"],part["transitions"]), (4,12,12))
        with self.assertRaises(ValueError):
            s.close([["100000",1,1]])

    def test_archive(self):
        with lzma.open(s.TABLE) as f:
            self.assertEqual(list(islice(f,1)), [b"1 1 _\n"])
            f.seek(0)
            n = k = 0
            h = sha256()
            while block := f.read(1 << 20):
                n += len(block)
                k += block.count(b"\n")
                h.update(block)
        self.assertEqual(k, s.STOP-s.FIRST)
        self.assertEqual(dict(bytes=n,sha256=h.hexdigest()), self.report["table"])

    def test_replay(self):
        from scripts import proof_replay as pr
        r = json.loads((s.ROOT/"results/decimal_six_lean.json").read_text())
        self.assertEqual(r["kernel_replay"], ["leanchecker","nanoda_bin"])
        for name, info in r["inputs"].items():
            self.assertEqual(pr.replay.digest(s.ROOT/name),info)

    @unittest.skipUnless((s.db.ENGINE/"audit_decimal_six").exists(), "xmake -b audit_decimal_six")
    def test_reject_edits(self):
        with TemporaryDirectory() as tmp:
            path = Path(tmp)/"rows"
            for row in ("1 2 _","1 1 J0","1 40 _","1 1 _"):
                path.write_text(row+"\n")
                with self.assertRaises(ValueError):
                    s.db.run("audit_decimal_six","--witnesses",source=path)
        with self.assertRaises(ValueError):
            s.compare([b"1 1 _"],[b"1 2 _"])

    @unittest.skipUnless(os.environ.get("LYCHRELF_CUDA") == "1","opt-in GPU check")
    def test_gpu(self):
        with TemporaryDirectory() as tmp:
            path = Path(tmp)/"rows"
            path.write_text("100000 1 1 ?\nGI71IA 15 39 ?\nGI71IA 15 39 384_\n1HE0I0 7 7 ?\n")
            rows = s.db.run("cuda_six",3,source=path).splitlines()
        # At fixed depth the GPU minimizes the encoded suffix, so an odd
        # completion can come first. The separate width search checks both.
        self.assertEqual(rows, ["100000 1 1 _","GI71IA 15 39 19D2","GI71IA 15 39 384_","1HE0I0 7 7 ?"])
