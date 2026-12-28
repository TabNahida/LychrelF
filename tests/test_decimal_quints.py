from hashlib import sha256
import json
import lzma
from pathlib import Path
from tempfile import TemporaryDirectory
import unittest

from scripts import decimal_quints as q


class DecimalQuints(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.report = json.loads(q.REPORT.read_text())

    def test_counts(self):
        table = self.report
        self.assertEqual(table["profiles"],18*19**4)
        for key in ("histogram","depths","witness_widths","improvements"):
            self.assertEqual(sum(table[key].values()),table["profiles"])
        self.assertEqual(table["histogram"]["30"],4)
        self.assertEqual(table["slowest"],list(q.THIRTY))
        self.assertEqual(table["maximum"],30)
        self.assertEqual(table["depths"]["12"],8)
        self.assertEqual(table["improvements"]["22"],16)
        self.assertEqual(table["improvements"]["0"],2246327)
        self.assertEqual(max(map(int,table["witness_widths"])),199)
        for word, row in table["examples"].items():
            s = row["start"]
            self.assertEqual([int(a)+int(b) for a,b in zip(s[:5],s[::-1])], list(q.d.decode(word)))
            for j in range(1,row["first"]+1):
                s = str(int(s)+int(s[::-1]))
                self.assertEqual(s==s[::-1], j==row["first"])
            self.assertEqual(s,row["palindrome"])

    def test_worst_cases(self):
        for word in q.THIRTY:
            sums = q.d.decode(word)
            self.assertTrue(all(q.d.safe(sums+c,29,free=True) for c in q.d.PREFIX))
            _, hit = q.d.witness(sums,"429171",30)
            self.assertEqual(hit,"49947954548924325652342984545974994")
        for word, mid in (("B886D","000727"),("G5670","000107")):
            sums = q.d.decode(word)
            self.assertTrue(q.d.safe(sums,5,free=True))
            self.assertFalse(q.d.safe(sums,6,free=True))
            q.d.witness(sums,mid,28)

    def test_inward_graph(self):
        self.assertEqual(q.exceptional(), self.report["exception"])
        self.assertEqual(self.report["exception"]["height"],6)

    def test_replay(self):
        r = json.loads((q.ROOT/"results/decimal_quints_lean.json").read_text())
        self.assertEqual(r["kernel_replay"],["leanchecker","nanoda_bin"])
        from scripts import proof_replay as pr
        for name, info in r["inputs"].items():
            self.assertEqual(pr.replay.digest(q.ROOT/name),info)

    def test_archive(self):
        data = lzma.decompress(q.ROWS.read_bytes())
        self.assertEqual(len(data),self.report["table"]["bytes"])
        self.assertEqual(sha256(data).hexdigest(),self.report["table"]["sha256"])
        self.assertEqual(data.count(b"\n"),18*19**4)
        self.assertTrue(data.startswith(b"10000 1 1 _\n"))

    @unittest.skipUnless((q.d.db.ENGINE/"audit_decimal_quints").exists(),
                         "xmake -b audit_decimal_quints")
    def test_lower_certificate_and_edits(self):
        raw = lzma.decompress(q.ROWS.read_bytes())
        with TemporaryDirectory() as tmp:
            p = Path(tmp)/"rows"
            p.write_bytes(raw)
            lines = q.d.db.run("audit_decimal_quints", source=p)
            self.assertEqual({a:int(b) for a,b in map(str.split,lines.splitlines())},
                             self.report["depths"])
            for damaged in (raw[:1024],raw.replace(b"10000 1 1",b"10000 1 2",1),
                            raw.replace(b"I9114 24",b"I9114 23",1)):
                self.assertNotEqual(damaged,raw)
                p.write_bytes(damaged)
                with self.assertRaises(ValueError):
                    q.d.db.run("audit_decimal_quints",source=p)
