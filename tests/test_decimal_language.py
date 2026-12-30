from hashlib import sha256
from itertools import product
import json
import unittest

from scripts import audit_decimal_language as reader, decimal_language as d


class DecimalLanguageTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.masks = d.witnesses()
        cls.levels, cls.absent = d.classify(cls.masks)
        cls.data = json.loads(d.REPORT.read_text())

    def test_evidence(self):
        self.assertEqual(self.levels, self.data["levels"])
        self.assertEqual(d.digest(self.absent), self.data["forbidden_sha256"])
        self.assertEqual(sha256(d.WORDS.read_bytes()).hexdigest(), self.data["witnesses_sha256"])
        self.assertEqual(self.absent[:4], ["11111", "110011", "110111", "111011"])
        self.assertEqual(d.visits(10000, 19), "1111010011110001010")
        self.assertEqual(self.levels[-1]["by_visits"][-1], 1)
        with self.assertRaisesRegex(ValueError, "positive input"):
            d.visits(0, 19)

    def test_search(self):
        for mask in map("".join, product("01", repeat=5)):
            self.assertEqual(reader.search(mask, filtered=False)[0], mask != "11111")
        self.assertTrue(reader.search("1111010011110001010")[0])
        self.assertEqual(reader.search("0011011"), (False, 3))
        self.assertEqual(reader.search("000000001001101"), (False, 90))
        self.assertEqual(reader.search("0001000000010110001"), (False, 114))

    def test_padded_centres(self):
        # Both edges are peeled off. 09 reverses to 90, never to 9.
        flat = reader.ENCODE[1, 0, 0, False]
        grow = reader.ENCODE[10, 0, 0, False]
        carry = reader.ENCODE[1, -1, 0, False]
        self.assertEqual(list(reader.centre("1", [flat], ["09"])), ["99"])
        self.assertEqual(list(reader.centre("0", [grow], ["09"])), ["099"])
        self.assertEqual(list(reader.centre("1", [carry], ["09"])), [])
        self.assertEqual(list(reader.centre("1", [flat], [""])), [""])
        self.assertEqual(list(reader.centre("0", [flat], [""])), [])

    def test_potential(self):
        self.assertEqual(self.levels[-1]["mean"], [2, 7])
        with self.assertRaisesRegex(ValueError, "invalid cycle"):
            d.potential({"00", "01", "10"}, "1")
        with self.assertRaisesRegex(ValueError, "maximum cycle"):
            d.potential({"00", "01", "10"}, "0")

    def test_automaton(self):
        # A direct check on sliding subwords. No minimization or trimming.
        blocked = set(self.absent[:15])
        graph, root = d.automaton(blocked)
        n = 12
        expected = sum(3**w.count("1") for w in map("".join, product("01", repeat=n))
                       if all(a not in w for a in blocked))
        self.assertEqual(d.power(graph, 3, n)[root], expected)
        # A finite path can enter a dead end after its last letter.
        self.assertEqual(d.core([(1, -1), (1, 2), (-1, -1)]), [(0, -1)])
        with self.assertRaisesRegex(ValueError, "transfer inequality"):
            d.peak([(0, 0)], 0, 1, d.SCALE, 0, 3)
        with self.assertRaisesRegex(ValueError, "early maximum"):
            d.peak([(0, 0)], 0, 1, 2*d.SCALE, 1, 3)

    def test_growth(self):
        self.assertEqual(d.matrices(self.absent, self.masks), self.data["graphs"])
        info = d.uniform(self.absent, self.masks)
        self.assertEqual(info, self.data["uniform"])
        self.assertEqual([v["count"] for v in info["peaks"]], [1000, 12331, 93274, 999505])
        self.assertEqual(info["peaks"][0]["radius_times_scale"][1], 1500548737809)

    def test_determinants(self):
        self.assertEqual(d.determinant([(0, 0)], 3), [1, -4])
        self.assertEqual(d.determinant([(1, -1), (-1, 0)], 4), [1, 0, -4])
        self.assertEqual(d.determinant([(0, 1), (1, -1), (-1, -1)], 2), [1, -2, 1])
        self.assertEqual(d.determinant([(0, 1), (0, 1)], 4), [1, -5])
        info = json.loads(d.SPECTRUM.read_text())
        self.assertEqual([v["content_exponent"] for v in info], [133, 164, 193, 234, 1078, 1377])
        for graph, row in zip(self.data["graphs"], info, strict=True):
            self.assertEqual(graph["core_size"], row["size"])
            if "isolation" in row:
                self.assertLess(row["isolation"]["upper_ppm"], 10**6)
                self.assertGreater(row["isolation"]["lower_ppm"], 10**6)

    def test_replay(self):
        info = json.loads(d.LEAN.read_text())
        self.assertEqual(info["kernel_replay"], ["leanchecker", "nanoda_bin"])
        self.assertEqual(info["wrong_proof_rejected_by_both"], d.KEYS[0])
        self.assertEqual(set(info["inputs"]), {"formal/"+m+".lean" for m in d.MODULES})
        for name, digest in info["inputs"].items():
            self.assertEqual(sha256((d.ROOT/name).read_bytes()).hexdigest(), digest, name)
        names = [s.split()[1] for s in info["statements"] if s.startswith("theorem ")]
        self.assertEqual([n.split(".{")[0] for n in names], list(d.KEYS))
