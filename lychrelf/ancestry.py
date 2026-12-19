"""Exact finite reverse trees for ordinary reverse-and-add.

Only nonpalindromic words are allowed, including the target. A profile
stores reflected sums from the outside in and the optional center digit.
All words of a profile have the same next integer. A reduced acyclic
trie merges identical sets of remaining profiles.
"""

from functools import cache

DIGITS = "0123456789ABCDEFGHIJKLMNOPQRSTUVWXYZ"


def parse(base, word):
    if not 2 <= base <= len(DIGITS):
        raise ValueError("base must lie in 2..36")
    if not word or word[0] == "0" or set(word)-set(DIGITS[:base]):
        raise ValueError("a positive canonical word in uppercase is required")
    return tuple(DIGITS.index(c) for c in word)


def step(base, word):
    w = parse(base, word)
    carry = 0
    out = []
    for x, y in zip(w, reversed(w)):
        carry, d = divmod(x+y+carry, base)
        out.append(DIGITS[d])
    if carry:
        out.append("1")
    return "".join(reversed(out))


def immediate(base, word):
    """At most one possible input profile per width, before palindrome filtering."""
    w = parse(base, word)
    for overflow in (0, 1):
        n = len(w)-overflow
        if n < 2 or (overflow and w[0] != 1):
            continue
        low = 0
        high = overflow
        sums = []
        for i in range(n//2):
            x, y = w[-1-i], w[i+overflow]
            q = x-low
            if q < y+base*high-1:
                q += base
            inside = y+base*high-q
            if not int(i == 0) <= q <= 2*base-2 or inside not in (0, 1):
                break
            low, high = (q+low)//base, inside
            sums.append(q)
        else:
            if n % 2:
                digit, remainder = divmod(w[overflow+n//2]+base*high-low, 2)
                if not remainder and 0 <= digit < base:
                    yield tuple(sums), digit
            elif low == high:
                yield tuple(sums), None


class Profiles:
    """An interned node has a terminal mask and one child per possible sum.

    In the mask, bit b denotes an even gap, bits 0 through b-1 a
    center digit. Node zero is the empty language.
    """

    def __init__(self, base, limit=None):
        self.base = base
        self.limit = limit
        self.nodes = [(0,)*(2*base)]
        self.ids = {self.nodes[0]: 0}
        self.root = 0

    def add(self, row):
        row = tuple(row)
        if row not in self.ids:
            if self.limit is not None and len(self.nodes) >= self.limit:
                raise RuntimeError("ancestry node limit reached, no conclusion")
            self.ids[row] = len(self.nodes)
            self.nodes.append(row)
        return self.ids[row]

    @classmethod
    def first(cls, base, word, limit=None):
        obj = cls(base, limit)

        def insert(v, sums, i, center):
            row = list(obj.nodes[v])
            if i == len(sums):
                row[0] |= 1 << (base if center is None else center)
            else:
                pos = sums[i]+1
                row[pos] = insert(row[pos], sums, i+1, center)
            return obj.add(row)

        for sums, center in immediate(base, word):
            obj.root = insert(obj.root, sums, 0, center)
        return obj

    def previous(self):
        """All profiles whose image is nonpalindromic and in this language."""
        b = self.base
        out = Profiles(b, self.limit)
        table = self.nodes

        unions = {}
        memo = {}

        def union(i, j):
            if not i or not j or i == j:
                return i or j
            if i > j:
                i, j = j, i
            if (i, j) in unions:
                return unions[i, j]
            a, d = out.nodes[i], out.nodes[j]
            row = [a[0] | d[0]]
            for x, y in zip(a[1:], d[1:]):
                row.append(union(x, y))
            unions[i, j] = out.add(row)
            return unions[i, j]

        def solve(v, overflow, c, z, differs, first):
            # On a growing step z is the unadjusted high digit deferred
            # from the preceding pair. Otherwise z is the high carry out.
            key = (((v*(b+1) + z+1)*2 + c)*2 + overflow)*4 + 2*differs + first
            if key in memo:
                return memo[key]
            row = table[v]
            dest = [0]*(2*b)
            if not first:
                # Even input. A growing step leaves a middle output digit.
                if differs:
                    if overflow and 0 <= z+c < b and (row[0] >> (z+c)) & 1:
                        dest[0] |= 1 << b
                    if not overflow and c == z and (row[0] >> b) & 1:
                        dest[0] |= 1 << b
                # Odd input. On growth the last two output digits are a pair.
                for digit in range(b):
                    h, x = divmod(2*digit+c, b)
                    if overflow:
                        y = z+h
                        accepted = (0 <= y < b and (differs or x != y)
                                    and (table[row[1+x+y]][0] >> b) & 1)
                    else:
                        accepted = h == z and differs and (row[0] >> x) & 1
                    if accepted:
                        dest[0] |= 1 << digit
            for q in range(int(first), 2*b-1):
                C, x = divmod(q+c, b)
                for h in (0, 1):
                    if overflow:
                        if first and h != 1:
                            continue
                        y, Z = z+h, q-b*h
                        if not -1 <= Z < b:
                            continue
                    else:
                        y, Z = q+h-b*z, h
                    if int(first) <= y < b and row[1+x+y]:
                        u = solve(row[1+x+y], overflow, C, Z, differs or x != y, False)
                        dest[1+q] = union(dest[1+q], u)
            memo[key] = out.add(dest)
            return memo[key]

        out.root = union(*(solve(self.root, g, 0, 0, False, True) for g in (0, 1)))
        memo.clear()
        unions.clear()
        out.ids.clear()
        del solve, union
        return out

    def measure(self):
        """Count nonpalindromic words by length and find the least at each length."""
        b = self.base

        @cache
        def visit(v):
            # For each width store all splits, palindromic splits,
            # least split and least nonpalindromic split.
            row = self.nodes[v]
            sums = {}

            def include(width, total, pal, least, good):
                if width in sums:
                    a, d, x, y = sums[width]
                    total += a
                    pal += d
                    least = min(x, least)
                    if y is not None and (good is None or y < good):
                        good = y
                sums[width] = total, pal, least, good

            for d in range(b+1):
                if (row[0] >> d) & 1:
                    word = DIGITS[d] if d < b else ""
                    include(len(word), 1, 1, word, None)
            for q, child in enumerate(row[1:]):
                if not child:
                    continue
                lo, hi = max(int(v == self.root), q-b+1), min(q, b-1)
                if lo > hi:
                    continue
                left, right = DIGITS[lo], DIGITS[q-lo]
                for width, (total, pal, x, y) in visit(child).items():
                    least = left+x+right
                    if left != right:
                        good = least
                    elif y is not None:
                        good = left+y+right
                    elif lo < hi:
                        good = DIGITS[lo+1]+x+DIGITS[q-lo-1]
                    else:
                        good = None
                    symmetric = pal if q % 2 == 0 and lo <= q//2 <= hi else 0
                    include(width+2, (hi-lo+1)*total, symmetric, least, good)
            return sums

        result = {}
        for n, (a, p, _, w) in visit(self.root).items():
            if bool(a-p) != (w is not None):
                raise ArithmeticError("inconsistent palindrome subtraction")
            if a>p:
                result[n] = (a-p, w)
        visit.cache_clear()
        return result


def levels(base, target, *, limit=None):
    """Yield the entire reverse tree by distance, including distance zero."""
    parse(base, target)
    if target == target[::-1]:
        raise ValueError("the target itself is a palindrome")
    yield {len(target): (1, target)}
    trie = Profiles.first(base, target, limit)
    while trie.root:
        counts = trie.measure()
        if not counts:
            break
        yield counts
        trie = trie.previous()
