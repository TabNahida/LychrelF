import json
from pathlib import Path
from tempfile import TemporaryDirectory
import unittest

from scripts import decimal_reach as d, decimal_guard_100m as g


class DecimalReach(unittest.TestCase):
    def test_split_replay(self):
        with TemporaryDirectory() as tmp:
            w = Path(tmp)
            a = g.controls(w)
            piece = g.middle(g.orbit.direct(196, a["first"]["steps"]).splitlines()[-1][5:],
                             a["first"]["fixed_pairs"])
            b = a["second"]
            cuts = w/"tail.cuts"
            t, checkpoint = g.restart("decimal_orbit", cuts, piece, b["steps"], 9)
            self.assertEqual(t, g.orbit.direct(piece, b["steps"]))
            end = g.orbit.direct(piece, b["steps"]-9).splitlines()[-1][5:]
            self.assertEqual(checkpoint["ends"], g.middle(end, checkpoint["fixed_pairs"]))
            with self.assertRaises(ValueError):
                g.restart("decimal_orbit", cuts, piece, b["steps"], b["steps"])

    def test_local_witness(self):
        q = d.delay.decode(d.CODE)
        _, hits = d.advance([q])
        self.assertEqual(hits, 0)
        x, p = d.delay.witness(q, d.CENTER, 14)
        self.assertEqual(len(x), 35)
        self.assertIn("hits 14", g.orbit.direct(x, 14))
        self.assertEqual(p, p[::-1])
        with self.assertRaises(ValueError):
            d.delay.witness(q, d.CENTER, 13)

    def test_whole_block(self):
        for text in ("1", "I", "10000", "999999", "8A9999I", d.CODE, "I"*17, "9"*17):
            q = d.delay.decode(text)
            y = list(d.images(q))
            for bit, pair in enumerate(y):
                z, pal = d.db.image(tuple(q), bit)
                self.assertEqual(pair, (bytes(z), pal))

    def test_free_middle(self):
        _, ends = d.source()
        for middle in ("", "0", "76543210", "9"*51, "104"*42):
            n = ends[:75]+middle+ends[75:]
            self.assertEqual(g.orbit.direct(n, 353).splitlines()[1], "hits")

    def test_reach(self):
        through, seed = d.source()
        info, tails, steps, prefixes = d.read(seed)
        with TemporaryDirectory() as tmp:
            d.start_replay(Path(tmp), seed, info, tails)
        data = json.loads(d.REPORT.read_text())
        prices = {v["word"]: v["price"] for v in data["future"]}
        self.assertEqual(d.result(through, seed, info, tails, steps, prefixes, prices), data)
        self.assertEqual((len(tails), steps[-1], data["guaranteed"]),
                         (14226, [14, 1139656, 135], 100733743))
        self.assertIn(d.CODE[5:], tails)
        with self.assertRaises(ValueError):
            d.result(through, seed, info, [], steps, prefixes, prices)
