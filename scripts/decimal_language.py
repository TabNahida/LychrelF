"""Classify decimal palindrome-visit masks through 19 additions.

Default: integer witnesses, minimally forbidden words, cycles and spectral brackets.
--native and --audit recheck every exclusion independently. --spectrum adds
exact spectral isolation and the contents of six determinant polynomials.
"""
from __future__ import annotations

import argparse
from collections import Counter
from fractions import Fraction
from hashlib import sha256
from pathlib import Path
import sys
from tempfile import TemporaryDirectory

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))
from scripts import decimal_bounds as bounds  # noqa: E402
from scripts.return_seeds import check, store  # noqa: E402

WORDS = ROOT / "results/decimal_language.txt"
REPORT = ROOT / "results/decimal_language.json"
LEAN = ROOT / "results/decimal_language_lean.json"
EXCLUSIONS = ROOT / "results/decimal_language_exclusions.json"
SPECTRUM = ROOT / "results/decimal_language_spectrum.json"
HORIZON = 19
MODULES = (
    "SignalBound", "SignalBlock", "CodedLychrel", "EndpointGrowth", "DyadicGrowth", "Ordinary",
    "MiddleDigits", "MiddleFlat", "MiddleGrowth", "StripStep", "SignalGates", "StripChain",
    "StripDigits", "SignalOrbit", "ResetDigit", "ResetSecond", "ResetEvent", "SignalMirror",
    "StripPadded", "LanguagePeel", "LanguageTrace", "LanguageExact", "LanguageSlice",
    "LanguageWords", "LanguageMass", "SignalUnits", "SignalLift", "SignalSwap", "SignalPrimes",
    "DecimalSignal", "SignalAddress", "SignalEncode", "SignalParity", "SignalUpper", "SignalFold",
    "DecimalHidden", "StripMerge", "DecimalStrip", "RunCertificate", "EndAgreement", "StripRead",
    "SignalRead", "SignalExamples", "DecimalCross", "SignalPulse", "SignalTurns", "SignalTracker",
    "SignalEleven", "SignalPalette", "SignalStencil", "DecimalTurns", "SignalIntegral",
    "SignalProject", "SignalBoxes", "DecimalProject", "SyntheticRows", "SyntheticSplit",
    "SyntheticPulse", "SyntheticLaurent", "SyntheticDomain", "SyntheticQuotient",
    "SyntheticFinite", "SyntheticAction", "SignalLabel", "SyntheticRecord", "SyntheticClosure",
    "SyntheticBounds", "LanguageCuts", "LanguagePeak", "DecimalLanguage",
)
KEYS = tuple("DecimalLanguage."+name for name in (
    "recognize", "exact_language", "slice_live", "pressure", "threshold", "all_windows", "radius",
    "nonnegative", "aligned_count", "blocks", "sandwich", "window_split", "split", "positive",
    "product", "mono", "nonzero", "parts", "combine", "records", "relax", "diagonal",
    "local_parts", "record_length", "front_real", "live", "factor_word", "aligned_shift", "legal",
    "reach", "actual", "exterior", "realizes", "restore", "trim_iff", "peel", "number",
    "wrap_lead", "pal_wrap", "unfold_core", "Machine.peak", "Machine.propagate", "Machine.onward",
    "Machine.relation", "Machine.same",
)) + ("DecimalSynthetic.gaussian_value", "DecimalStrip.full_cell")


def replay(write, folder):
    from scripts import proof_replay as pr
    data = pr.verify(folder, MODULES, list(KEYS))
    data["inputs"] = {"formal/"+m+".lean": pr.replay.digest(ROOT/"formal"/(m+".lean"))
                      for m in MODULES}
    store(LEAN, data, write)
    print("Replayed", data["declarations_checked"], "declarations.", flush=True)


# A directed cycle certifies each lower bound. The upper bounds are
# verified separately, on the entire overlap graph, including transients.
CYCLES = (
    "1", "1", "1", "1", "01111", "1010111", "0111100", "11110001010", "1000100111", "01",
    "101000101010110000011110001010001", "00101000101100100010101110000001001111000101",
    "001010010001010110000100010011110", "000001010001101000101000100010101011",
    "11000101000000011", "000101000000001111",
    "000000100111100010100000000001111000001100000100000101011100000",
    "00111100010100000000", "111000101000000000001",
)
SPECTRA = ((12, 2, 80), (13, 2, 0), (15, 3, 48), (16, 3, 0), (18, 4, 96), (19, 4, 0))
SCALE = 10**12


def visits(x, n):
    check(x > 0, "positive input")
    word = ""
    for _ in range(n):
        x += int(str(x)[::-1])
        s = str(x)
        word += "1" if s == s[::-1] else "0"
    return word


def witnesses(path=WORDS):
    pairs = {}
    for line in path.read_text().splitlines():
        mask, start = line.split()
        check(len(mask) == HORIZON and visits(int(start), HORIZON) == mask, "wrong witness")
        check(mask not in pairs and str(int(start)) == start, "duplicate or malformed witness")
        pairs[mask] = start
    check(len(pairs) == 9360, "witness count")
    return pairs


def potential(words, cycle):
    k = len(next(iter(words)))
    extended = cycle*(1+(k-1+len(cycle)-1)//len(cycle))
    check(all(extended[j:j+k] in words for j in range(len(cycle))), "invalid cycle")
    value = Fraction(cycle.count("1"), len(cycle))
    a, d = value.numerator, value.denominator
    edges = [(w[:-1], w[1:], d*int(w[-1])-a) for w in sorted(words)]
    price = dict.fromkeys({u for u, _, _ in edges} | {v for _, v, _ in edges}, 0)
    for _ in range(len(price)):
        changed = False
        for u, v, weight in edges:
            if price[v] < price[u]+weight:
                price[v] = price[u]+weight
                changed = True
        if not changed:
            break
    check(all(price[v]-price[u] >= w for u, v, w in edges), "not a maximum cycle")
    return dict(cycle=cycle, mean=[a, d], maximum_price=max(price.values()))


def classify(pairs):
    words = {""}
    absent, data = [], []
    for n, cycle in enumerate(CYCLES, 1):
        # Both proper factors of length n-1 must occur. All proper
        # factors are then automatic. Include both letters when n=1.
        candidates = {w+c for w in words for c in "01" if (w+c)[1:] in words}
        words = {w[:n] for w in pairs}
        check(words <= candidates, "missing contiguous factor")
        no = sorted(candidates-words)
        absent.extend(no)
        counts = Counter(w.count("1") for w in words)
        check(0 in counts, "missing all-zero mask")
        data.append(dict(steps=n, count=len(words), minimal_forbidden=len(no),
                         by_visits=[counts[j] for j in range(max(counts)+1)],
                         **potential(words, cycle)))
    check(len(absent) == 3171 and len(data) == HORIZON, "classification size")
    check([w for w in words if w.count("1") == 11] == ["1111010011110001010"], "peak")
    return data, absent


def digest(words):
    return sha256("".join(s+"\n" for s in words).encode()).hexdigest()


def exclusions(absent, native, audit):
    counts = None
    if native:
        with TemporaryDirectory() as d:
            path = Path(d) / "masks.txt"
            path.write_text("".join(s+"\n" for s in absent))
            lines = bounds.run("decimal_language", source=path).splitlines()
        counts = []
        for word, line in zip(absent, lines, strict=True):
            mask, verdict, size = line.split()
            check(word == mask and verdict == "no", f"unexpected acceptance of {mask}")
            counts.append(int(size))
    if audit:
        from scripts import audit_decimal_language as reader
        values = []
        for word in absent:
            found, number = reader.search(word)
            check(not found, f"audit accepts {word}")
            values.append(number)
        check(counts is None or values == counts, "traversal mismatch")
        counts = values
    check(counts is not None, "choose a verifier")
    check(sum(counts) == 2776249, "state count")
    return dict(visited=sum(counts), largest=max(counts),
                states_sha256=digest(f"{w} {m}" for w, m in zip(absent, counts, strict=True)))


def automaton(forbidden):
    # Remember the longest suffix which is a proper prefix of a forbidden
    # factor. Every such prefix is itself allowed, by minimality.
    prefixes = {w[:j] for w in forbidden for j in range(len(w))} | {""}

    def link(w):
        while w not in prefixes:
            if w in forbidden:
                return None
            w = w[1:]
        return w

    rows = {w: (link(w+"0"), link(w+"1")) for w in sorted(prefixes)}
    classes = dict.fromkeys(prefixes, 0)
    while True:
        types = {}
        update = {w: types.setdefault((classes.get(x, -1), classes.get(y, -1)), len(types))
                  for w, (x, y) in rows.items()}
        if classes == update:
            break
        classes = update
    return list(types), classes[""]


def core(graph):
    keep = set(range(len(graph)))
    while True:
        dest = {v for u in keep for v in graph[u]}
        new = keep & dest & {u for u in keep if set(graph[u]) & keep}
        if keep == new:
            break
        keep = new
    ids = {u: i for i, u in enumerate(sorted(keep))}
    return [(ids.get(graph[u][0], -1), ids.get(graph[u][1], -1)) for u in ids]


def power(graph, b, n, start=None):
    # -1 goes to the rejecting sink, kept zero by the final sentinel.
    x = [1]*len(graph)+[0] if start is None else start
    for _ in range(n):
        x = [x[i]+b*x[j] for i, j in graph]+[0]
    return x


def bracket(graph, b):
    p = power(graph, b, 512)
    q = power(graph, b, 1, p)
    check(min(p[:-1]) > 0, "transient state")
    lo = min(x*SCALE//y for x, y in zip(q, p, strict=True) if y)
    hi = max((x*SCALE+y-1)//y for x, y in zip(q, p, strict=True) if y)
    check(hi-lo <= 10, "bracket too wide")
    return [lo, hi]


def peak(graph, start, b, slope, j, height):
    """Integer certificate for a uniform bound, using the untrimmed graph."""
    p, q = slope, SCALE
    check(0 <= j < height, "peak time")
    state = [1]*len(graph)+[0]
    counts = []
    for _ in range(height+1):
        counts.append(state[start])
        back, state = state, power(graph, b, 1, state)
    check(all(q*y <= p*x for x, y in zip(back, state, strict=True)), "transfer inequality")
    left, right = p**j, counts[j]*q**j
    for i, value in enumerate(counts):
        check((value*left == right) if i == j else (value*left < right), "early maximum")
        left *= q
        right *= p
    return counts[j]


def uniform(absent, masks):
    raw, start = automaton(set(absent))
    graph = core(raw)
    rows = []
    for b, j in enumerate((12, 11, 11, 12), start=1):
        bounds = bracket(graph, b)
        value = peak(raw, start, b, bounds[1], j, 512)
        # At the maximizing time the relaxation is exact.
        check(j <= HORIZON and value == sum(b**w.count("1") for w in {m[:j] for m in masks}),
              "missing peak witnesses")
        rows.append(dict(weight=b, radius_times_scale=bounds, time=j, count=value))
    return dict(window=HORIZON, comparison=512, start=start, states=len(raw),
                transitions_sha256=digest(f"{i} {j}" for i, j in raw), peaks=rows)


def matrices(absent, masks):
    all_rows = []
    for h, b, k in SPECTRA:
        raw, start = automaton({w for w in absent if len(w) <= h})
        check(power(raw, b, h)[start] == sum(b**w.count("1") for w in {m[:h] for m in masks}),
              "weighted graph count")
        graph = core(raw)
        interval = bracket(graph, b)
        check(interval[0] > 2*SCALE if k else interval[1] < 2*SCALE, "threshold")
        all_rows.append(dict(steps=h, weight=b, states=len(raw), core_size=len(graph),
                             radius_times_scale=interval,
                             matrix_sha256=digest(f"{i} {j}" for i, j in graph)))
    return all_rows


def isolate(graph, b, k):
    """Bound all but one eigenvalue of T**k by 2**k. No rounded inputs."""
    size = len(graph)
    a = power(graph, b, k)
    check(min(a[:-1]) > 0, "zero diagonal scale")
    w = power(graph, b, k, a)

    def row(i):
        p = [0]*size
        p[i] = 1
        for _ in range(k):
            q = [0]*(size+1)
            for (x, y), r in zip(graph, p, strict=True):
                q[x] += r
                q[y] += b*r
            p = q[:-1]
        return p

    s = a.index(max(a))
    pivot = row(s)
    bound = Fraction(0)
    for i in range(size):
        if i != s:
            total = sum(abs(x*a[s]-y*a[i])*z for x, y, z in
                        zip(row(i), pivot, a[:-1], strict=True))
            total += 16*abs(w[i]*a[s]-w[s]*a[i])
            bound = max(bound, Fraction(total, a[i]*a[s]))
    lower = Fraction(15*w[s], 16*a[s])
    check(bound < 2**k < lower, "eigenvalue isolation failed")
    return dict(power=k, pivot=s, upper_ppm=-(-bound*10**6//2**k),
                lower_ppm=lower*10**6//2**k)


def multiply(p, q, degree):
    result = [0]*(min(degree+1, len(p)+len(q)-1))
    for i, x in enumerate(p):
        if x:
            for j in range(min(len(q), len(result)-i)):
                if q[j]:
                    result[i+j] += x*q[j]
    while result and result[-1] == 0:
        result.pop()
    return result


def components(graph, rev, allowed):
    """Two iterative passes for the cyclic strongly connected components."""
    seen = set()
    order = []
    for v in sorted(allowed):
        stack = [v]
        while stack:
            i = stack.pop()
            if i < 0:
                order.append(~i)
            elif i not in seen:
                seen.add(i)
                stack.append(~i)
                stack.extend(j for j in graph[i] if j in allowed)
    for v in reversed(order):
        if v in seen:
            part = set()
            stack = [v]
            while stack:
                i = stack.pop()
                if i in seen:
                    seen.remove(i)
                    part.add(i)
                    stack.extend(rev[i])
            if len(part) > 1 or v in graph[v]:
                yield part


def determinant(graph, b):
    """Return det(I-X T), constant coefficient first, without trailing zeros."""
    rev = [[] for _ in graph]
    for i, row in enumerate(graph):
        for j in row:
            if j >= 0:
                rev[j].append(i)

    def solve(vertices):
        result = [1]
        for part in components(graph, rev, vertices):
            size = len(part)

            def score(i):
                incoming = sum(z in part for z in rev[i])
                outgoing = sum(z in part for z in graph[i])
                return -incoming*outgoing, i

            v = min(part, key=score)
            other = solve(part-{v})
            ids = {j: i for i, j in enumerate([v]+sorted(part-{v}))}
            rows = [(ids.get(graph[i][0], -1), ids.get(graph[i][1], -1)) for i in ids]
            # The Schur complement at v is 1 minus the first-return
            # series. Erase the coordinate at v after each multiplication.
            visits = [1]+[0]*size
            first = [1]
            for _ in range(size):
                visits = [visits[i]+b*visits[j] for i, j in rows]+[0]
                first.append(-visits[0])
                visits[0] = 0
            factor = multiply(other, first, size)
            result = multiply(result, factor, len(vertices))
        return result

    return solve(set(range(len(graph))))


def polynomial(graph, b, k):
    coeff = determinant(graph, b)
    size = len(graph)
    check(coeff[0] == 1 and len(coeff) <= size+1, "characteristic degree")
    # det(2zI - T) = sum_i c_i (2z)**(size-i). The leading coefficient is
    # a power of two, so no odd prime can divide the content.
    valuation = min(size-i+(c & -c).bit_length()-1 for i, c in enumerate(coeff) if c)
    data = dict(size=size, weight=b, zeros=size+1-len(coeff),
                content_exponent=valuation, coefficients_sha256=digest(map(str, coeff)))
    if k:
        data["isolation"] = isolate(graph, b, k)
    return data


def arithmetic(absent):
    result = []
    for h, b, k in SPECTRA:
        graph = core(automaton({w for w in absent if len(w) <= h})[0])
        result.append(dict(steps=h, **polynomial(graph, b, k)))
    return result


def verify(native=False, audit=False, spectrum=False, write=False):
    masks = witnesses()
    data, absent = classify(masks)
    check(masks["1111010011110001010"] == "10000", "peak input")
    report = dict(witnesses_sha256=sha256(WORDS.read_bytes()).hexdigest(), levels=data,
                  forbidden_sha256=digest(absent), scale=SCALE, graphs=matrices(absent, masks),
                  uniform=uniform(absent, masks))
    print("Verified", len(masks), "witnesses, cycle bounds, radii and four uniform estimates.", flush=True)
    if native or audit or write:
        counts = exclusions(absent, native or write, audit or write)
        store(EXCLUSIONS, counts, write)
        print("Checked", len(absent), "exclusions and", counts["visited"], "states.", flush=True)
    if spectrum or write:
        store(SPECTRUM, arithmetic(absent), write)
        print("Checked six determinants and three isolation bounds.", flush=True)
    store(REPORT, report, write)
    return report


def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--native", action="store_true")
    ap.add_argument("--audit", action="store_true")
    ap.add_argument("--spectrum", action="store_true")
    ap.add_argument("--lean", action="store_true")
    ap.add_argument("--write", action="store_true",
                    help="rebuild reports, including both searches and all spectra")
    args = ap.parse_args()
    verify(args.native, args.audit, args.spectrum, args.write)
    if args.lean:
        with TemporaryDirectory() as folder:
            replay(args.write, Path(folder))


if __name__ == "__main__":
    main()
