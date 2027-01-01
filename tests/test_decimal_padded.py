"""Check both ends of the decimal padding bounds and reject invalid proof steps."""
from hashlib import sha256
import json
import os
from pathlib import Path
from tempfile import TemporaryDirectory
import lzma
import subprocess
import unittest

from scripts import decimal_padded as p, decimal_padded_lower as lower


class Padded(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.nodes, cls.roots = p.lower()
        cls.table = json.loads(p.REPORT.read_text())

    def test_examples(self):
        times = [10, 14, 14, 16, 16, 25, 25, 31, 31]+[64]*4+[70]*4
        rows = self.table["rows"]
        self.assertEqual([r["first"] for r in rows], times)
        self.assertEqual(self.table["nodes"], len(self.nodes)-1)
        self.assertEqual(self.table["archive"], p.d.db.digest(p.TABLE))
        for i, z in enumerate(p.EXAMPLES):
            r = rows[i]
            self.assertEqual((r["lower_from"], r["first"]), p.bound(self.roots, i))
            self.assertEqual(p.start(i, z), r["start"])
            self.assertEqual(p.expiry(r["start"], r["first"]), (r["first"], r["palindrome"]))
            if i > 9:
                self.assertTrue(p.unrestricted(self.nodes, p.pattern(i), r["first"]))
                self.assertEqual(r["path"], p.real_path(i, z, r["first"]))
            self.assertEqual(len(r["path"]), r["free"])
        self.assertEqual(rows[9]["profiles"], ["89I7", "8EI2"])
        self.assertEqual(rows[9]["middles"], 135)
        self.assertEqual([r["shortest"] for r in rows[:16]], [len(z) for z in p.EXAMPLES[:16]])
        self.assertNotIn("shortest", rows[16])
        self.assertEqual(sum(r["tested"] for r in rows[:16]), 638378696)

    def test_paths(self):
        self.assertEqual(p.trace(9, p.CARRIES), self.table["false_history"])
        self.assertEqual(len(p.trace(17, lower.PATH17)), 70)
        self.assertEqual(p.path(0, 6), "000000")
        self.assertNotEqual(p.start(2, "004"), p.start(2, "4"))
        for bad in (p.CARRIES[:-1], p.CARRIES+"0", "X"+p.CARRIES[1:]):
            with self.assertRaises(ValueError):
                p.trace(9, bad)
        with self.assertRaises(ValueError):
            lower.trace(17, lower.PATH17[:-1])

    def test_corruption(self):
        with lzma.open(p.TABLE, "rt") as src:
            rows = list(src)
        first = next(i for i, v in enumerate(rows) if v.startswith("! "))
        for rev in (rows[:first], rows[:first]+["! 0 9 1"], rows+rows[-1:],
                    rows[:first+1]+rows[:1], rows[:first]+["! 0 10 999999"]):
            with self.assertRaises(ValueError):
                p.read_tree(rev)
        for k, z in ((-1, "0"), (1, "A"), (6, "1 0")):
            with self.assertRaises(ValueError):
                p.start(k, z)
        with self.assertRaises(ValueError):
            p.expand("1H_3")

    def test_later(self):
        data = json.loads(lower.report.read_text())
        self.assertEqual(p.d.db.digest(lower.archive), data["archive"])
        clock = {row["zeros"]: row["through"] for row in data["levels"]}
        self.assertEqual(clock, {k: n for k, (n, _) in lower.CUTS.items()})
        self.assertEqual([clock[i] for i in (17,20,24,25,28,32)], [84,104,139,151,165,200])
        for row in data["marks"]:
            self.assertEqual(lower.trace(row["zeros"], row["path"]), row["forced_carry_conflicts"])
        self.assertEqual(data["examples"], [
            lower.witness(k, z, lower.height(k)[1]) for k,z in lower.EXAMPLES.items()])
        self.assertTrue({17,18,19}.issubset(lower.EXAMPLES))
        self.assertEqual(lower.height(19), (17, 85))
        with lzma.open(lower.archive, "rb") as src:
            k, raw, nodes = next(lower.records(src, 17))
        self.assertEqual(len(nodes)-1, data["levels"][0]["nodes"])
        self.assertEqual(p.pairs.digest(raw), data["levels"][0]["sha256"])
        self.assertEqual(k, 17)
        self.assertEqual(sum(len(ids)==1 for _,_,ids in nodes), 6)
        with self.assertRaises(ValueError):
            lower.read(raw.decode("ascii").splitlines(), 18)

    def test_proof_fingerprints(self):
        inputs = {"formal/"+m+".lean": sha256((p.ROOT/"formal"/(m+".lean")).read_bytes()).hexdigest()
                  for m in p.MODULES}

        def verify(path, programs, first):
            receipt = json.loads(path.read_text())
            self.assertEqual(receipt["inputs"], inputs)
            self.assertEqual(receipt["programs"], {
                name+".lean": sha256(text.encode()).hexdigest() for name, text in programs})
            self.assertEqual(receipt["kernel_replay"], ["leanchecker", "nanoda_bin"])
            self.assertEqual(receipt["wrong_proof_rejected_by_both"],
                             "DecimalDelay.Padded196."+first)
            return receipt

        base = verify(p.PROOF, p.programs(self.nodes, self.roots), "exact0")
        self.assertEqual(base["certificate"], sha256(p.TABLE.read_bytes()).hexdigest())
        with lzma.open(lower.archive, "rb") as src:
            for k, raw, nodes in lower.records(src):
                if k not in lower.FORMAL or nodes is None:
                    continue
                name = f"K{k}."
                result = verify(lower.proof_path(k), lower.programs(k, nodes), name+"lower")
                self.assertEqual(result["certificate_sha256"], sha256(raw).hexdigest())
                keys = [s.split()[1].split(".")[-1] for s in result["statements"]
                        if s.startswith("theorem ")]
                self.assertEqual("sharpCut" in keys, k == 17 or k-1 in lower.EXAMPLES)
                for j in lower.EXAMPLES:
                    self.assertEqual("exact"+str(j) in keys, lower.height(j)[0] == k)

    def test_105(self):
        for k in range(20, 24):
            word = lower.EXAMPLES[k]
            self.assertEqual(lower.height(k), (20, 105))
            sums = [int(x)+int(y) for x, y in zip(word, word[::-1])]
            m = len(word)
            profile = "".join(p.d.ALPHABET[q] for q in sums[:m//2])
            profile += word[m//2] if m%2 else "_"
            self.assertEqual(p.expand(profile), word)
            left = p.expiry(p.start(k, word), 105)
            self.assertEqual(left[0], 105)
            self.assertEqual(left, p.expiry(p.start(k, p.expand(profile, True)), 105))
        z = lower.EXAMPLES[23]
        self.assertEqual(profile, "A4EACI91G93_")
        self.assertEqual(len(p.start(23, z)), 74)
        for k in range(24):
            self.assertEqual(p.start(23, z), p.start(k, "0"*(23-k)+z+"0"*(23-k)))


@unittest.skipUnless(p.ENGINE.is_file() and lower.native.is_file(), "build decimal_padded and decimal_padded_lower")
class NativePadded(unittest.TestCase):
    def test_integer(self):
        for k in (0, 1, 2, 3, 5, 6, 7):
            t = p.bound(p.lower()[1], k)[1]
            m = len(p.EXAMPLES[k])
            r = p.shortest(k, t, p.EXAMPLES[k], True)
            hits = [w for job in p.blocks(k, t, m, size=97) for w in p.replay_block(job)]
            self.assertEqual(r["profiles"], hits)

    def test_lanes(self):
        for k, t, m in ((0,10,0), (3,16,2), (5,25,4), (9,64,7)):
            args = [p.ENGINE, str(k), str(t), str(m)]
            native = subprocess.check_output(args, text=True)
            scalar = subprocess.check_output([*args, "--scalar"], text=True)
            self.assertEqual(native, scalar)
        for job in ((11,64,13,0,100), (10,64,11,24760900,24760990)):
            self.assertIsInstance(p.replay_block(job), list)

    def test_proof_or_mark(self):
        for k, t, budget in ((1,13,None), (0,9,2), (9,63,1)):
            args = [lower.native, str(k), str(t)]
            if budget is not None:
                args.append(str(budget))
            nodes = [(b"",0,())]
            for line in subprocess.check_output(args, text=True).splitlines():
                p.pairs.read_node(line, nodes, t)
            self.assertEqual(nodes[-1][:2], (p.pattern(k), t))
        self.assertEqual(subprocess.check_output([lower.native,"0","6"]), b"? 000000\n")

    def test_frontier(self):
        for k, t, expected in ((9, 63, ""), (9, 64, p.d.ALPHABET), (17, 70, "4ACH"),
                               (0, 10, "3478")):
            cells = subprocess.check_output([lower.native, "--frontier", str(k), str(t), "1"],
                                            text=True).splitlines()
            self.assertEqual(cells, list(expected))

    @unittest.skipUnless(os.getenv("LYCHRELF_CUDA") == "1", "CUDA opt-in")
    def test_cuda(self):
        gpu = p.ENGINE.with_name("cuda_padded")

        def call(*args):
            return subprocess.check_output([gpu, *map(str, args)], text=True).splitlines()

        def reject(*args):
            self.assertNotEqual(subprocess.run([gpu, *map(str, args)],
                                               capture_output=True).returncode, 0)

        for k, t in [(9, 64), (21, 105), (24, 166)]:
            lines = call("--audit", k, t, 0, 29, 64)
            self.assertEqual(len(lines), 30)
            self.assertTrue(all(line.startswith("audit ") for line in lines))
        number = 21570488554102
        expected = f"hit 23 105 22 {number} A4EACI91G93_ {lower.EXAMPLES[23]}"
        self.assertEqual(call(23, 105, 22, 22, 1, number), [expected])
        self.assertEqual(call("--through", 23, 107, 22, 22, 1, number)[0], expected)
        with TemporaryDirectory() as d:
            path = Path(d)/"prefixes"
            path.write_text("00\nA4\nII\n")
            offset = (number//19**2)*3+1
            self.assertEqual(call("--prefixes", path, 23, 105, 22, 22, 1, offset), [expected])
            lines = call("--audit", "--prefixes", path, 23, 105, 22, 29, 28, offset)
            self.assertEqual(len(lines), 8)
            for text in ("", "AA\nAA\n", "A\nAA\n", "I\n3\n", "A!\n", "3333333\n"):
                path.write_text(text)
                reject("--prefixes", path, 23, 105, 22, 22, 1)
        for args in [(1, 0, 1, 1, 1), (21, 105, 2, 3, 100, 19),
                     (12, 200, 20, 29, 10), ("--audit", 1, 10, 0, 5, 2049)]:
            reject(*args)

    def test_reject(self):
        for exe, args in ((p.ENGINE, ["0","11","0"]), (p.ENGINE, ["0z","10","0"]),
                          (p.ENGINE, ["2","14","3","--audit","10","8"]),
                          (lower.native, ["0","10","1"]), (lower.native, ["-1","1"]),
                          (lower.native, ["1","0"]),
                          (lower.native, ["--frontier","14","70","0"]),
                          (lower.native, ["--frontier","14","70","7"])):
            result = subprocess.run([exe,*args], capture_output=True)
            self.assertNotEqual(result.returncode, 0, args)


if __name__ == "__main__":
    unittest.main()
