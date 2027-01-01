"""Check the checkpoint replay on short full integers and deliberate corruptions."""
from copy import deepcopy
import json
import os
import subprocess
from pathlib import Path
from tempfile import TemporaryDirectory
import unittest

from scripts import decimal_checkpoint as cp

c = cp.c
WORD = "196"+"0"*150+"196"


def fixtures(folder):
    word = WORD
    for j in range(1, 5):
        p = cp.Piece(folder, j, 50)
        d = c.Leg(folder, j, 50, c.CAP)
        if j == 1:
            depth = len(word)//2
        # Compute a genuine complete reference, retaining the whole middle.
        text = cp.orbit.direct(word, 50)
        for key in ("paired", "digits"):
            p.file(key).write_text(text)
        with d.cuts.open("xb") as out:
            r = subprocess.run([cp.db.ENGINE/"decimal_guard", "--seed", str(depth), "50",
                                str(c.CAP)], input=word+"\n", text=True, stdout=out,
                               stderr=subprocess.PIPE, check=True)
        stats = cp.guard.checked(r.stderr)
        p.file("stats").write_text(json.dumps(stats))
        word = text.splitlines()[-1][5:]
        depth = stats[2]


class Checkpoint(unittest.TestCase):
    @unittest.skipUnless((cp.db.ENGINE/"decimal_guard").exists() and
                         (cp.db.ENGINE/"audit_decimal_guard").exists(), "build guard and auditor")
    def test_cutting(self):
        with TemporaryDirectory() as d:
            folder = Path(d)
            fixtures(folder)
            steps = dict(depth=len(WORD)//2, count=4, steps=50)
            answer = cp.run(folder, WORD, "verify", jobs=2, **steps)
            x = cp.orbit.parse(cp.orbit.direct(WORD, 200), 200, seed=WORD)
            self.assertEqual(answer[1:], x[:3])
            for mode in ["pairs", "digits"]:
                self.assertEqual(cp.run(folder, WORD, mode, resume=True, **steps), answer)
            piece = cp.Piece(folder, 2, 50)
            for key, transform in (
                    ("paired", lambda z: z.replace(b"hits", b"hits 4")),
                    ("digits", lambda z: z[:-1]),
                    ("cuts", lambda z: z[:16]+b"\x00"*8+z[24:]),
                    ("stats", lambda z: json.dumps(json.loads(z)[:2]+[10, 60, 0]).encode())):
                path = piece.file(key)
                old = path.read_bytes()
                path.write_bytes(transform(old))
                with self.assertRaises(ValueError):
                    cp.run(folder, WORD, "verify", **steps)
                path.write_bytes(old)

    def test_malformed(self):
        with TemporaryDirectory() as d:
            p = cp.Piece(Path(d), 1)
            p.file("digits").write_text("123\n")
            with self.assertRaises(ValueError):
                p.paired("151", 2)
            with self.assertRaises(ValueError):
                cp.reference(p.file("digits"))
            with self.assertRaises(ValueError):
                cp.run(p.folder, "151", "invalid")
            with self.assertRaises(ValueError):
                cp.run(p.folder, "151", "verify", jobs=0)

    @unittest.skipUnless(os.getenv("LYCHRELF_CUDA") == "1", "CUDA opt-in")
    def test_device(self):
        for steps in (37, 128, 173, 256):
            with TemporaryDirectory() as d:
                seed = "196"+"0"*600+"196"
                args = dict(depth=len(seed)//2-12, steps=steps, count=3)
                folder = Path(d)
                a = cp.run(folder, seed, "pairs", **args)
                self.assertEqual(a, cp.run(folder, seed, "digits", **args))
                self.assertEqual(a, cp.run(folder, seed, "verify", **args))
                self.assertEqual(a[1:], cp.orbit.parse(cp.orbit.direct(seed, 3*steps),
                                                       3*steps, seed=seed)[:3])
                with self.assertRaises(ValueError):
                    cp.run(folder, seed, "pairs", **args)

    @unittest.skipUnless(os.getenv("LYCHRELF_CUDA") == "1", "CUDA opt-in")
    def test_overlapping_reference(self):
        # The short reference is read all the way through. The two ends
        # of the corresponding, longer inputs are still disjoint.
        for gap in (300, 301):
            with TemporaryDirectory() as d:
                seed = "196"+"0"*gap+"196"
                args = dict(depth=len(seed), steps=53, count=2, overlap=True)
                folder = Path(d)
                a = cp.run(folder, seed, "pairs", **args)
                self.assertEqual(a, cp.run(folder, seed, "digits", **args))
                self.assertEqual(a, cp.run(folder, seed, "verify", **args))
                for middle in ("", "1", "9619", "0"*113):
                    word = seed+middle+seed
                    b = cp.orbit.parse(cp.orbit.direct(word, 106), 106, seed=word)
                    self.assertEqual(a[1:3], b[:2])
                with self.assertRaises(ValueError):
                    cp.run(folder, seed, "verify", depth=len(seed), steps=53, count=2)
                with self.assertRaises(ValueError):
                    cp.Piece(folder, 3, 53, overlap=True).paired(seed, len(seed)+1)

    def test_report(self):
        data = json.loads(cp.REPORT.read_text())
        cp.verify_summary(data)
        for field in ("through", "digits", "remaining", "max_agreement", "tail_states"):
            changed = deepcopy(data)
            changed[field] += 1
            with self.assertRaises(ValueError):
                cp.verify_summary(changed)
        old = json.loads(c.WIDE.read_text())
        self.assertEqual(data["overlap"]["matched_pairs"], old["remaining"])
        self.assertEqual(data["overlap"]["digits"], old["digits"])
        self.assertEqual(data["overlap"]["through"], old["through"])
        full = data["whole_orbit"]
        self.assertEqual(sum(full["mismatch_counts"]), data["through"]+1)
        self.assertEqual(full["max_agreement"], 43)
        self.assertEqual(full["times"], [21_917_038, 105_958_266])
        with self.assertRaises(ValueError):
            cp.verify_summary({**data, "sums_sha256": "0"*64})
        for key, field, index, value in (
                ("whole_orbit", "mismatch_counts", 1, full["mismatch_counts"][1]+1),
                ("whole_orbit", "times", 0, 0),
                ("endpoint", "sums", 2, 19)):
            changed = deepcopy(data)
            changed[key][field][index] = value
            with self.assertRaises(ValueError):
                cp.verify_summary(changed)
        changed = deepcopy(data)
        changed["times"][0] += 1
        changed["whole_orbit"]["times"][1] += 1
        with self.assertRaises(ValueError):
            cp.verify_summary(changed)


if __name__ == "__main__":
    unittest.main()
