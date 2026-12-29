from collections import Counter, defaultdict
from itertools import product
import json
from math import prod
import random
import subprocess
import unittest

from scripts import decimal_grid as g, decimal_strip as s


def counts(starts, parents):
    families = defaultdict(list)
    for x in starts:
        families[s.step(x)].append(x)
    nonroots = [x for x in starts if parents[x]]
    supported = {s.step(x) for x in nonroots}
    m, a = len(starts), len(nonroots)
    u = sum(len(families[y]) for y in supported)
    return (m, len(supported), u, a, sum(parents[x] for x in nonroots),
            m-a, m-u, len(families)-len(supported))


def brute(w, image_only=False):
    domain = range(10**(w-1), 10**w)
    parents = Counter(s.step(x) for x in domain)
    groups = defaultdict(list)
    for x in domain:
        if s.pair(x, 0) >= 12:
            key = s.orbit(x, 2) if image_only else s.history(x, s.even(w), 6)
            groups[key].append(x)
    return {str(block[0]): counts(block, parents) for block in groups.values()}


def parent_count(x):
    """Try each pair sum independently by its low output digit and one incoming carry."""
    word = str(x)
    w = len(word)
    assert int(word[0]) >= 3
    total = 0
    for carries in product((0, 1), repeat=w//2):
        q = []
        for j, carry in enumerate(carries):
            q.append(int(word[-1-j])+10*carry-(carries[j-1] if j else 0))
        if q[0] == 0 or min(q) < 0 or max(q) > 18:
            continue
        for mid in range(10 if w%2 else 1):
            all_sums = q+([2*mid] if w%2 else [])+q[::-1]
            if sum(v*10**j for j, v in enumerate(all_sums)) == x:
                total += prod(sum(0 <= v-u <= 9 for u in range(int(j == 0), 10))
                              for j, v in enumerate(q))
    return total


def split_words(sums, center=""):
    digits = [range(max(v-9, int(j == 0)), min(9, v)+1) for j, v in enumerate(sums)]
    for left in product(*digits):
        right = [v-u for v, u in zip(sums, left)]
        yield int("".join(map(str, left))+center+"".join(map(str, right[::-1])))


class DecimalGridTest(unittest.TestCase):
    def test_brute(self):
        for w in (2, 3, 4):
            data = brute(w)
            words = list(data)
            want = list(data.values())
            self.assertEqual([g.totals(*g.weights(g.sums(x))) for x in words], want)
            self.assertEqual(g.batch(words, g.ENGINE, 8), want)

    def test_multiple_switches(self):
        for middle in ("4", "", "0"):
            tail = [8] if not middle else []
            groups = []
            for u, v in product((1, 10), (0, 9)):
                groups.append([18, 8, u, 12, v]+tail)
            # The last neighbours have opposite signs, so the second site is fixed.
            for q in groups:
                word = str(next(split_words(q, middle)))
                self.assertEqual(g.parameters(g.profile(word))[0], 1)
        # All four combinations produce different images with identical even cuts.
        rows = [[18, 1, i, 1, j] for i, j in product((1, 10), (9, 18))]
        starts = [x for q in rows for x in split_words(q, "4")]
        samples = [next(split_words(q, "4")) for q in rows]
        self.assertEqual(len({s.step(x) for x in samples}), 4)
        self.assertEqual(len({s.history(x, s.even(11), 6) for x in samples}), 1)
        self.assertEqual(len({s.step(x) for x in starts}), 4)
        self.assertEqual(len({s.orbit(x, 2) for x in starts}), 1)
        self.assertEqual(len(starts), 4*11**2)
        parents = {x: parent_count(x) for x in starts}
        want = counts(starts, parents)
        self.assertEqual(g.batch(list(map(str, samples)), g.ENGINE, 8), [want]*4)

    def test_sharp(self):
        for w in range(2, 42):
            for h in range(max(0, (w-3)//4)+1):
                k, factors = g.parameters(g.profile(g.witness(w, h)))
                self.assertEqual((k, g.old.combine(factors)), (h, g.maximum(w, h)))
        for w, h in ((1, 0), (4, 1), (11, 3), (27, -1)):
            with self.assertRaises(ValueError):
                g.maximum(w, h)

    def test_random(self):
        rng = random.Random(196)
        words = ["9"+"".join(str(rng.randrange(10)) for _ in range(w-2))+"8"
                 for w in (*range(2, 45), 101, 318, 807, 1044)]
        self.assertEqual(g.native_profiles(words), list(map(g.profile, words)))
        for word, result in zip(words, g.batch(words, g.ENGINE, 8)):
            q = g.sums(word)
            self.assertEqual(g.digits(q), bytes(map(int, str(s.step(int(word))))))
            self.assertEqual(g.totals(*g.weights(q)), result)
        for bad in ("", "0", "10", "999x", "0999"):
            with self.assertRaises(subprocess.CalledProcessError):
                subprocess.run([g.ENGINE], input=bad, text=True, check=True, capture_output=True)

    def test_report(self):
        rows = json.loads(g.REPORT.read_text())
        g.verify_table(rows)
        self.assertEqual([row["switches"] for row in rows], [3577637, 7240528])
        rows[0]["switches"] += 1
        with self.assertRaises(ValueError):
            g.verify_table(rows)
