"""Checks for protection and the independent high/low digit replay."""
from dataclasses import replace
from hashlib import sha256
import json
from pathlib import Path
import random
import subprocess
from tempfile import TemporaryDirectory
import unittest

from scripts import decimal_chain as chain


class ChainInputTests(unittest.TestCase):
    def test_word(self):
        q = chain.load_sum_word()
        self.assertEqual(chain.split_counts(q), {"2": 2968780, "3": 1465979,
                                                 "5": 746074, "7": 362703})
        self.assertEqual(chain.opposite(chain.representative(q).encode(), len(q)), q)
        self.assertEqual(sha256(q).hexdigest(),
                         "705749b2ca6f9b500d425a34564d63ed0b787b080c569e6b502e52cd0aa0e76d")

    def test_wide_word(self):
        q = chain.load_sum_word(wide=True)
        self.assertEqual(len(q), chain.WIDE_DEPTH)
        self.assertEqual(chain.split_counts(q), {"2": 7319650, "3": 3617212,
                                                 "5": 1840122, "7": 895027})
        self.assertEqual(chain.opposite(chain.representative(q).encode(), len(q)), q)

    def test_incomplete(self):
        with self.assertRaises(ValueError):
            chain.representative(b"\1\2\x13")
        with self.assertRaises(ValueError):
            chain.opposite(b"1234", 3)
        with TemporaryDirectory() as temp:
            p = Path(temp)/"endpoint"
            p.write_text("196\n")
            with self.assertRaises(ValueError):
                chain.load_sum_word(p)
        with self.assertRaisesRegex(ValueError, "depth link"):
            chain.combine([([34, 32], "1", "BC"), ([31, 28], "0", "CA")])
        with self.assertRaisesRegex(ValueError, "mismatch link"):
            chain.combine([([34, 32], "1", "BC"), ([32, 28], "0", "BA")])

    def test_report(self):
        self.check_report(json.loads(chain.REPORT.read_text()), chain.LEGS, chain.DEPTH)

    def test_wide_report(self):
        data = json.loads(chain.WIDE.read_text())
        self.check_report(data, chain.WIDE_LEGS, chain.WIDE_DEPTH)
        self.assertEqual(data["extra_archive"], chain.db.digest(chain.MORE))
        self.assertEqual(data["sums_sha256"], sha256(chain.load_sum_word(wide=True)).hexdigest())
        self.assertEqual(data["through"], 150000000)
        self.assertEqual(data["checked_overlap"], 20461000)
        self.assertEqual(data["matched_pairs"], 84540)
        self.assertEqual((data["previously_ambiguous_step"], data["resolved_digits"]),
                         (120461578, 49858792))
        self.assertEqual((data["previous_horizon"], data["previous_digits"]),
                         (120461599, 49858800))

    def check_report(self, data, legs, depth):
        self.assertEqual(data["archive"], chain.db.digest(chain.ARCHIVE))
        self.assertEqual(data["source_sha256"], chain.previous()["first"]["integer_sha256"])
        rows = data["segments"]
        self.assertEqual(len(rows), legs)
        self.assertEqual(rows[0][0], depth)
        self.assertEqual(rows[-1][1], data["remaining"])
        for a, b in zip(rows, rows[1:]):
            self.assertEqual(a[1], b[0])
        n = sum(row[2]-2*row[0] for row in rows)
        self.assertEqual(n, data["gains"])
        self.assertEqual(n+data["start_width"], data["digits"])
        self.assertEqual(sum(row[3] for row in rows), data["tail_states"])
        self.assertEqual(data["through"], data["start"]+len(rows)*chain.STEPS)
        self.assertEqual(sum(data["mismatch_counts"]), 1+data["additional"])
        self.assertEqual(len(data["times"]), data["mismatch_counts"][-1])
        self.assertEqual(data["max_agreement"], max(row[5] for row in rows))
        self.assertEqual(data["frequency_intercept"], 23*data["endpoint"]["frequency"]+22)
        self.assertEqual(data["joint_saving"],
                         data["through"]-2*(data["digits"]-3)-data["endpoint"]["joint"])


@unittest.skipUnless(all((chain.db.ENGINE/x).is_file() for x in (
    "decimal_chain", "decimal_orbit", "audit_decimal_guard")), "build the decimal orbit tools")
class ChainNativeTests(unittest.TestCase):
    def test_restart(self):
        chain.controls()

    def test_concrete_carries(self):
        rng = random.Random(196)
        with TemporaryDirectory() as temp:
            j = 0
            for depth in (30, 31, 32, 33, 61, 63, 64, 65, 127, 158, 161):
                for middle in (b"", b"0", b"9"):
                    for q in (bytes([18, 17, 14])+bytes([9])*(depth-3),
                              bytes([18, 17])+rng.randbytes(depth-2)):
                        sums = q[:2]+bytes(d % 19 for d in q[2:])
                        w = chain.representative(sums)
                        word = w[:depth]+middle.decode()+w[depth:]
                        expected = chain.orbit.direct(word, 4)
                        for plain in (True, False):
                            j += 1
                            leg = chain.Leg(Path(temp), j, 4, 128)
                            counts = leg.generate(word, plain)
                            self.assertEqual(leg.transcript.read_text(), expected)
                            self.assertEqual(counts,
                                             chain.guard.audit(leg.cuts, leg.transcript, depth,
                                                               leg.steps, leg.cap, len(word)))

    @unittest.skipUnless((chain.db.ENGINE/"audit_decimal_chain").is_file(), "build the tiled replay")
    def test_tiles(self):
        # Cross two internal joins, the moving centre and the 80/96-row
        # batch boundaries. Force a fallback at both artificial edges.
        q = bytearray(chain.load_sum_word()[:272521])
        with TemporaryDirectory() as temp:
            for case, steps in enumerate((193, 97)):
                if case:
                    q[1024:2100] = bytes([9])*1076
                seed = chain.representative(q)
                reference = chain.Leg(Path(temp), 10*case+1, steps, 128)
                expected = reference.generate(seed)
                ordinary = reference.replay(seed, expected)
                for plain in (False, True):
                    leg = replace(reference, index=reference.index+1+int(plain))
                    self.assertEqual(leg.generate(seed, plain, tiles=2), expected)
                    self.assertEqual(leg.cuts.read_bytes(), reference.cuts.read_bytes())
                    self.assertEqual(leg.transcript.read_bytes(), reference.transcript.read_bytes())
                    self.assertEqual(leg.replay(seed, expected, tiles=2), ordinary)
                data = bytearray(reference.cuts.read_bytes())
                data[8*80+7] ^= 1
                reference.cuts.write_bytes(data)
                with self.assertRaises(subprocess.CalledProcessError):
                    subprocess.run([chain.db.ENGINE/"audit_decimal_chain", str(steps),
                                    reference.cuts, "2"], input=seed+"\n", text=True,
                                   check=True, capture_output=True)

    def test_forged(self):
        with TemporaryDirectory() as temp:
            s = "196"+"0"*90+"196"
            leg = chain.Leg(Path(temp), 1, 20, 256)
            counts = leg.generate(s)
            with self.assertRaises(ValueError):
                leg.generate(s)
            with self.assertRaises(ValueError):
                leg.replay(s, (*counts[:-1], counts[-1]+1))
            with self.assertRaises(ValueError):
                replace(leg, steps=19).depth()
            original = leg.transcript.read_bytes()
            leg.transcript.write_bytes(original.replace(b"hits\n", b"hits 4\n"))
            with self.assertRaisesRegex(ValueError, "replay disagrees"):
                leg.replay(s, None)
            leg.transcript.write_bytes(original)
            data = bytearray(leg.cuts.read_bytes())
            data[14] ^= 1
            leg.cuts.write_bytes(data)
            with self.assertRaisesRegex(ValueError, "literal verification"):
                leg.replay(s, None)
            with self.assertRaises(subprocess.CalledProcessError):
                subprocess.run([chain.db.ENGINE/"decimal_chain", "48", "1", "256", leg.cuts],
                               input=s, text=True, check=True, capture_output=True)
            self.assertEqual(leg.cuts.read_bytes(), data)


if __name__ == "__main__":
    unittest.main()
