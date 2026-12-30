from hashlib import sha256
from itertools import product
import json
from random import Random
import unittest

from scripts import decimal_history as h


def journey(x, k):
    s = str(x)
    bits = ""
    for _ in range(k):
        x += int(s[::-1])
        bits = str(len(str(x))-len(s))+bits
        s = str(x)
    return s, bits


class DecimalHistory(unittest.TestCase):
    @unittest.skipUnless((h.decimal_bounds.ENGINE/"decimal_reverse_path").is_file(), "build with xmake")
    def test_ancestor_search(self):
        rng = Random(196)
        for width in (2, 3):
            for k in (1, 2, 3, 4):
                reachable = {journey(x, k) for x in range(10**(width-1), 10**width)}
                for bits in map("".join, product("01", repeat=k)):
                    m = width+bits.count("1")
                    targets = {str(rng.randrange(10**(m-1), 10**m)) for _ in range(12)}
                    targets.update(y for y, _ in reachable if len(y) == m)
                    cases = sorted(targets)
                    for goal, word in zip(cases, h.ancestry(cases, bits), strict=True):
                        self.assertEqual(word != "none", (goal, bits) in reachable)
                        if word != "none":
                            self.assertEqual(len(word), width)
                            self.assertEqual(journey(int(word), k), (goal, bits))
        for bits in ("", "a", "1"*12, "0"*12, "0102"):
            with self.assertRaises(ValueError):
                h.ancestry(["1200"], bits)
        for target in ("01", "1", "-90", "2f"):
            with self.assertRaises(ValueError):
                h.ancestry([target], "0")

    def test_cuts(self):
        data = json.loads(h.TABLE.read_text())
        root = h.Net((tuple(data["outer"]), 11))
        frontier = {"": root}
        for _ in range(11):
            new = {}
            for bits, graph in frontier.items():
                for g in (0, 1):
                    next_graph, _ = h.transition(graph, g, False)
                    if next_graph.root:
                        new[bits+str(g)] = next_graph
            frontier = new
        self.assertEqual(set(frontier), {h.BITS+"00", h.BITS+"01"})
        graph = h.Net((tuple(data["inner"]), data["center"]))
        for g in map(int, h.BITS):
            self.assertNotEqual(graph.root, 0)
            graph, _ = h.transition(graph, g, True)
        self.assertEqual(graph.root, 0)

    def test_arbitrary_gaps(self):
        data = json.loads(h.TABLE.read_text())
        rng = Random(11)
        for n in (0, 1, 2, 7, 45, 128):
            gaps = [("0"*n, "9"*n), ("9"*n, "0"*n),
                    tuple("".join(rng.choices("0123456789", k=n)) for _ in range(2))]
            for left, right in gaps:
                x = data["first_digits"]+left+data["middle"]+right+data["last_digits"]
                self.assertEqual(len(x), 134+2*n)
                target, bits = journey(int(x), 11)
                self.assertEqual(bits, h.BACKWARD)
                y, _ = journey(int(x), 10)
                self.assertEqual(h.profile(y, 15), (tuple(data["outer"]), 11))
                p = (len(y)-73)//2
                self.assertEqual(h.profile(y[p:-p]), (tuple(data["inner"]), data["center"]))
                self.assertEqual(len(target), 138+2*n)
                for k in range(12):
                    w, _ = journey(int(x), k)
                    self.assertNotEqual(w, w[::-1])

    def test_coalescence(self):
        early = h.decimal_forest.targets()
        words = h.compute(h.DIGITS.read_text().strip(), h.BACKWARD)
        self.assertEqual((len(words[0]), len(words[-1])), (87250, 87254))
        self.assertEqual(words[-1], early[-1])
        self.assertFalse(any(x == y for x, y in zip(words[8:11], early[:3])))
        h.check_sources(words, early, False)

    def test_growth_and_split_count(self):
        # Resolve opposing pairs independently by listing all admissible digits.
        data = json.loads(h.TABLE.read_text())
        root = h.DIGITS.read_text().strip()
        head, middle, tail = (data[k] for k in ("first_digits", "middle", "last_digits"))
        self.assertEqual(len(head+middle+tail), 134)
        self.assertEqual(len(root), 134+2*data["gap"])
        rng = Random(196)

        def splits(word):
            hi, lo = [], []
            total = 1
            for i in range(len(word)//2):
                q = int(word[i])+int(word[-1-i])
                digits = [j for j in range(int(i == 0), 10) if 0 <= q-j < 10]
                total *= len(digits)
                d = rng.choice(digits)
                hi.append(str(d))
                lo.append(str(q-d))
            return total, "".join(hi+lo[::-1])

        count, new = splits(root)
        encoded = h.d.render(count, data["siblings"]["digits"], 10)
        self.assertEqual(sha256(encoded.encode()).hexdigest(), data["siblings"]["sha256"])
        self.assertEqual(h.decimal_forest.direct(new), h.decimal_forest.direct(root))
        base = head+middle+tail
        self.assertEqual(splits(base)[0], data["split_factor"])
        self.assertEqual(data["split_factor"], 580147665253306422084627333120000000000)
        for n in (0, 1, 4, 20, 64):
            family = set()
            reference = head+"0"*n+middle+"9"*n+tail
            for _ in range(16):
                weight, y = splits(reference)
                self.assertEqual(weight, 10**n * data["split_factor"])
                self.assertEqual(journey(int(y), 1), journey(int(reference), 1))
                self.assertNotIn(y, family)
                family.add(y)
                self.assertNotEqual(y, y[::-1])
                # Redistribute the fixed digits first, then insert two unrelated strings.
                _, z = splits(base)
                a, b = ("".join(rng.choices("0123456789", k=n)) for _ in range(2))
                stretched = z[:22]+a+z[22:-22]+b+z[-22:]
                self.assertEqual(journey(int(stretched), 1), journey(int(head+a+middle+b+tail), 1))

    def test_proof(self):
        for path, names in ((h.REPORT, h.NAMES), (h.MASS_REPORT, h.MASS_NAMES)):
            report = json.loads(path.read_text())
            self.assertEqual(report["theorems"], names)
            self.assertEqual(report["kernel_replay"], ["leanchecker", "nanoda_bin"])
            for name, digest in report["inputs"].items():
                self.assertEqual(sha256((h.ROOT/name).read_bytes()).hexdigest(), digest)
