"""Check arithmetic carry tests, two-adic counts and the exact dyadic obstruction."""
from __future__ import annotations

import argparse
from math import gcd, prod
from pathlib import Path
import sys
from tempfile import TemporaryDirectory

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))
from scripts.return_seeds import check, store  # noqa: E402

REPORT = ROOT/"results/decimal_signal.json"
LEAN = ROOT/"results/decimal_signal_lean.json"
MODULES = (
    "CodedLychrel", "EndpointGrowth", "DyadicGrowth", "Ordinary", "MiddleDigits",
    "MiddleFlat", "MiddleGrowth", "StripStep", "StripChain", "StripDigits", "SignalBound",
    "SignalBlock", "SignalGates", "SignalOrbit", "SignalMirror", "SignalUnits", "SignalLift",
    "SignalSwap", "SignalPrimes", "DecimalSignal",
    "SignalAddress", "SignalParity", "SignalUpper", "SignalEncode", "SignalFold",
    "DecimalHidden",
    "RunCertificate", "EndAgreement", "StripMerge", "DecimalStrip", "StripRead", "SignalRead",
    "SignalExamples", "DecimalCross", "SignalPulse", "SignalTurns",
    "SignalTracker", "SignalEleven", "SignalPalette", "SignalStencil", "DecimalTurns",
    "SignalIntegral", "SignalProject", "SignalBoxes", "DecimalProject", "SignalLabel",
    "DecimalSequence", "PanelFive", "PanelSharp", "PanelRow", "PanelRestore", "PanelLayer",
    "PanelOrbit", "PowerBases", "PowerAncestors", "PowerCount", "EvenEntrance",
    "PositiveSteps", "DecimalPanel",
)
KEYS = tuple("DecimalPanel."+name for name in (
    "positive_steps", "strict_steps", "real_mark", "palindrome", "same", "complete",
    "Coherent.readback", "Coherent.advance", "Coherent.handoff", "Reads.unique",
    "GoodRow.restore", "GoodRow.output", "GoodRow.mode", "right_edge", "real_fit",
    "six_sharp", "as_real", "real_clash", "six", "five", "decrease",
)) + tuple("DecimalSignal."+name for name in (
    "coding", "compressed", "intact", "label_exact", "bounded_kernel",
    "projection_test", "infinite_columns", "unique_series", "legal_test", "digits_test",
    "primitive_reading", "infinite_exact", "block_exact", "collapsed", "row_identity",
    "integral", "modFive", "modLift",
    "sample_gap", "actual_eleven", "full_eleven", "word_turn", "projected", "generator",
    "woven_split", "eleven", "eleven_all", "certify", "verified", "swing_split",
    "folded_split",
    "observed", "safe_inputs", "mismatch", "separates", "scaled", "rejects", "first_reading",
    "second_reading", "details", "extract", "audit_ok", "turns", "real_turns",
    "crossings_turn", "pair_diff", "pulse_identity", "constant_term", "linear_term",
    "pulse_weight",
    "sharp", "lower", "disjoint", "concealed", "swing", "construct", "manufacture", "range",
    "scan", "parity", "capacity", "upper",
    "obstruction", "complete", "bridge", "injective", "price", "missed", "small_unit",
    "finite_tests", "hidden", "shorter", "new_part", "cost", "accounting", "tail_rounds",
    "protected_window", "actual", "strict_moving", "moving", "single", "prefix_eq",
    "propagation", "forever", "previous", "advance", "join_iff", "identical", "exact_test",
    "safe", "criterion", "det", "smooth_rounds", "block_safe", "integral_criterion",
))


def replay(write, folder):
    from scripts import proof_replay as pr
    data = pr.verify(folder, MODULES, list(KEYS))
    data["inputs"] = {"formal/"+m+".lean": pr.replay.digest(ROOT/"formal"/(m+".lean"))
                      for m in MODULES}
    store(LEAN, data, write)
    print("Replayed", data["declarations_checked"], "declarations.", flush=True)


W = "10101001010100101000100010101001001110000111000110000"
D = tuple(10**int(b) for b in W)
C, A, B = 2**21, 2**11*11**21, 5**21
N, K = A-B, A+B
PAIR = (32985835, 84204379)
BANK = (207609117, 248663264, 297604731, 362588654, 1436974590, 2853080115,
        5471992897, 6249646598, 6654767320, 25153333866)
FREE = (4, 11, 16, 18, 20, 22, 34, 41, 47, 50, 51)
STENCIL = (
    106, 107, 106, 107, 8, 9, 106, 106, 107, 106, 107, 22, 23, 106, 106, 107, 32, 33, 36, 106,
    40, 41, 44, 106, 106, 107, 106, 107, 68, 69, 106, 68, 69, 106, 68, 69, 68, 69, 82, 82,
    106, 82, 83, 82, 83, 94, 106, 94, 95, 94, 100, 102, 106,
)
PRIMES = (3, 39607, 222871639, 572306041687)
MASK = 2**64-1


def letter(key, i):
    x = (key*23+i+0x9e3779b97f4a7c15) & MASK
    x = ((x ^ (x >> 30))*0xbf58476d1ce4e5b9) & MASK
    x = ((x ^ (x >> 27))*0x94d049bb133111eb) & MASK
    return (x ^ (x >> 31)) % 19


def word(key, bank):
    return "".join(chr(65+(8 if bank and not i else letter(key, i)))
                   for i in range(20 if bank else 15))


def advance(s):
    return str(int(s)+int(s[::-1]))


def seed(keys, depth, radius, run, bank=True):
    """The long reference supplies only the two outside digit strings."""
    ref = (ROOT/"results/decimal_55143.txt").read_text().strip()
    w = ref[:500]+ref[-500:]
    for _ in range(47):
        w = advance(w)
    pairs, positions = [], []
    for key in keys:
        q = [ord(c)-65 for c in word(key, bank)]
        positions.append(depth+len(pairs)+radius+len(q)+run-2)
        pairs.extend([18]*radius+[18-x for x in q[::-1]]+[9]*run+q+[0]*radius)
    high = "".join(str(min(9, t)) for t in pairs)
    low = "".join(str(max(0, t-9)) for t in reversed(pairs))
    return w[:depth]+high+low+w[-depth:], positions


def gate(x, y, d, j):
    """Direct evaluation of base-ten prefix and suffix integers."""
    high = int(x[:j])+int(x[-j:][::-1])-d*int(y[:j])
    carry = (int(x[-j:])+int(x[:j][::-1]))//10**j
    return high, carry


def trace(start, positions, anchors=()):
    rows = [start]
    signals = [""]*len(positions)
    check(start != start[::-1], "palindromic input")
    for d in D*2:
        x = rows[-1]
        y = advance(x)
        check(y != y[::-1] and 10**(len(y)-len(x)) == d, "output or growth")
        if anchors:
            check(len({gate(x, y, d, j) for j in anchors}) == 1, "anchor mismatch")
        for i, j in enumerate(positions):
            a, c = gate(x, y, d, j)
            check(a == d*c-1 and (a, c) == gate(x, y, d, j+1), "neutral gates")
            check(int(x[j])+int(x[-j-1]) == 9 and
                  (int(y[j]), int(y[-j-1])) == (9*c, 9-9*c), "cell")
            signals[i] += str(c)
        rows.append(y)
    for s in signals:
        check(all(d == 1 or s[i] != s[i+1] for i, d in enumerate(D*2)), "turn")
    return rows, signals


def segments(x):
    """Ten independent paired pieces between eleven matching cuts."""
    return [(x[j:j+222], x[-j-222:-j]) for j in range(80, 2300, 222)]


def splice(x, order):
    parts = segments(x)
    return (x[:80]+"".join(parts[i][0] for i in order)+x[2300:-2300]
            +"".join(parts[i][1] for i in reversed(order))+x[-80:])


def subtract(u, v):
    return tuple(int(x)-int(y) for x, y in zip(u, v, strict=True))


def score(diff):
    """Numerator at the right endpoint with zero initial value and no 11."""
    r, den = 0, 1
    for i, delta in enumerate(diff):
        d = D[i % 53]
        den *= d
        r = (d+1)*r+den*delta
    return r


def path(start, diff, scale):
    z = [start]
    for i, delta in enumerate(diff):
        d = D[i % 53]
        q, r = divmod((d+1)*z[-1], d)
        check(r == 0, "nonintegral recurrence")
        z.append(q+scale*delta)
    return z


def observed():
    rows, bits = [], []
    for k in PAIR:
        x, pos = seed([k], 18, 5, 43, False)
        tr, (s,) = trace(x, pos)
        check(pos == [79] and len(x) == 202, "real example")
        rows.append(dict(key=k, sums=word(k, False), start=x, cut=pos[0],
                         history=s, end=tr[-1]))
        bits.append(s)
    diff = subtract(*bits)
    check([(i, x) for i, x in enumerate(diff) if x] == [(51, -1), (104, 1)], "cross")
    check(path(22*B, diff, 11*K)[-1] == 22*B and
          11*score(diff) == -22*C*C*B*N and gcd(22*C*C*B*N, K) == 1, "exact order")
    pulse = tuple(int(i == 51) for i in range(53))
    check(path(22*B, pulse, -11*A)[-1] == 0 and
          path(0, pulse, 11*B)[-1] == 22*B and score(pulse) == 2*C*B, "Laurent identity")
    return rows


def packed():
    x, pos = seed(BANK, 25, 3, 44)
    rows, ss = trace(x, pos)
    check(len(x) == 1850 and len(set(ss)) == 10, "ten histories")
    orders = []
    for i, s in enumerate(ss):
        check(all(a != b for a, b in zip(s[:53], s[53:], strict=True)), "second half")
        for t in ss[:i]:
            delta = subtract(s, t)
            check(score(delta[:53]) == -score(delta[53:]), "opposite scores")
            # Multiplication by K clears the denominator of the closed solution.
            q, r = divmod(-11*score(delta[:53]), C)
            check(r == 0 and path(q, delta, 11*K)[-1] == q, "scaled path")
            orders.append(K//gcd(K, 11*score(delta)))
    y, p = seed(BANK+BANK[:1], 25, 69, 44)
    anchors = tuple(range(80, 2301, 222))
    reference, tapes = trace(y, p, anchors)
    check(len(y) == 4934 and tapes == ss+ss[:1] and
          p == [j+76 for j in anchors] and len(set(segments(y))) == 10, "strip library")
    check(splice(y, range(10)) == y, "source decomposition")
    check(all(t[:8] != t[-8:][::-1] for t in reference), "fixed exterior")
    check(all(len(set(segments(x))) == 10 for x in reference), "separated images")
    profiles = [tuple(int(h)+int(l) for h, l in zip(top, bottom[::-1], strict=True))
                for top, bottom in segments(y)]
    check(len(set(profiles)) == 10, "distinct initial pair sums")
    choices = [prod(10-abs(q-9) for q in profile) for profile in profiles]
    check(len(str(sum(choices))) == 76, "number of independent splits")
    for order in ([9, 9, 1, 8, 3, 0, 0, 2, 9], [0], []):
        r, ts = trace(splice(y, order), [156+222*i for i in range(len(order))])
        check(ts == [ss[i] for i in order] and
              r == [splice(s, order) for s in reference], "reordered strip trajectory")
    from collections import Counter
    return dict(start=x, end=rows[-1], entries=[
        dict(key=k, sums=word(k, True), cut=j, history=s)
        for k, j, s in zip(BANK, pos, ss, strict=True)],
        pair_orders={str(t): n for t, n in sorted(Counter(orders).items())},
        library=dict(width=len(y), anchors=anchors, offset=76,
                     base_width=494, digits_per_piece=444, choices=choices,
                     total_per_piece=sum(choices), separated_through=106))


def kernel(modulus, periods=1):
    """Count periodic homogeneous paths with a small transfer matrix."""
    total = 0
    for k in range(modulus):
        v = [int(i == k) for i in range(modulus)]
        for d in D*periods:
            v = [sum(x for i, x in enumerate(v) if (d*j-(d+1)*i) % modulus == 0)
                 for j in range(modulus)]
        total += v[k]
    return total


def tracker():
    """Independent exact dynamic program for the eleven readings."""
    states = {(i, 2, False) for i in range(0, 8, 2)}
    count = len(states)
    for i, d in enumerate(D):
        states = {(b, -x if d == 10 else 2, hit or x != 0)
                  for a, need, hit in states for x in (-1, 0, 1)
                  if need in (2, x) and (not x or i not in FREE)
                  for b in range(8) if (d*b-(d+1)*a-11*d*x) % 8 == 0}
        count += len(states)
    check(states == {(5, 2, True), (0, 2, False), (3, 2, True)}, "residue tracker")
    return count


def turns():
    k = [kernel(m) for m in (2, 4, 8)]
    check(k == [2**16, 2**19, 2**21], "homogeneous counts")
    for i, m in enumerate((2, 4, 8)):
        check(kernel(m, 2) == k[i]**2 and 2**4 % m == 0, "last four flat steps")
    def decode(n):
        flags = {j: (n >> i) & 1 for i, j in enumerate(FREE)}
        return tuple(flags.get(k//2, 0) ^ (k % 2) for k in STENCIL)
    for n in range(1 << len(FREE)):
        s = decode(n)
        check(all(d == 1 or s[i] != s[i+1] for i, d in enumerate(D)), "flip rule")
        check(all(s[j] == (n >> i) & 1 for i, j in enumerate(FREE)), "readback")
        check(path(0, subtract(s, decode(0)), B)[-1] % 2 == 0, "stencil")
    return dict(kernel_mod_2_4_8=k, smith_counts_2_4_8=[13, 1, 2],
                unrestricted_bits=32, turn_bits=len(FREE), readings=FREE,
                stencil=STENCIL, tracker_states=tracker())


def representatives():
    return [i for i in range(53) if D[i-1] == 1]


def extend(values):
    out = []
    for i in range(53):
        out.append(next(values) if D[i-1] == 1 else -out[-1])
    return out


def coefficients():
    # The mod-2 equation forces the last value before each growth to vanish
    # if its own step is flat. A preceding run of growths then vanishes too.
    heads = representatives()
    coeff = []
    for k in heads:
        z = extend(iter(int(j == k) for j in heads))
        if all(not x or d != 1 or D[(j+1) % 53] != 10 for j, (x, d) in enumerate(zip(z, D))):
            coeff.append((k, score(z)))
    check(len(heads) == 32 and len(coeff) == 16, "signed alphabet")
    check(2*sum(abs(c) for j, c in coeff) < C*N, "no wraparound")
    return coeff


def solutions(coeff, modulus):
    """Meet in the middle on the 16 remaining signed representatives."""
    from itertools import product
    def half(chunk):
        for w in product((-1, 0, 1), repeat=len(chunk)):
            yield sum(x*c for x, (_, c) in zip(w, chunk)) % modulus, w
    seen = {}
    for a, left in half(coeff[:8]):
        seen.setdefault(a, []).append(left)
    for b, right in half(coeff[8:]):
        for left in seen.get(-b % modulus, ()):
            signs = dict(zip((k for k, _ in coeff), left+right))
            yield "".join("0+-"[signs.get(k, 0)] for k in representatives())


def signed(pattern):
    check(len(pattern) == 32, "representatives")
    return extend(iter({"+": 1, "-": -1, "0": 0}[c] for c in pattern))


def residues(diff, m):
    pairs = {(r, r) for r in range(m)}
    for t, x in enumerate(diff):
        d = D[t % 53]
        pairs = {(a, c) for a, b in pairs for c in range(m)
                 if (d*c-(d+1)*b-11*d*x) % m == 0}
    return pairs


def is_prime(n):
    from math import isqrt
    return n > 1 and all(n % i for i in range(2, isqrt(n)+1))


def threshold():
    check(prod(PRIMES) == K and all(map(is_prime, PRIMES)), "K factorization")
    coeff = coefficients()
    p = PRIMES[2]
    # Smaller divisors of K not dividing 3*39607 must equal p.
    zero = "0"*32
    a, b = "00+000+00--0-000000-0+--00-0--00", "00-000-00--0--000+0+0+0-0+-0+0-0"
    minus = a.translate(str.maketrans("+-", "-+"))
    check(sorted(solutions(coeff, p)) == sorted((a, minus, zero)), "three signed patterns")
    check(list(solutions(coeff, PRIMES[3])) == [zero], "large prime test")
    for pattern, divisor, m in ((a, p, 2), (b, 3*39607, 8)):
        z = signed(pattern)
        check(gcd(score(z), K) == divisor, "failed divisor")
        full = z+[-t for t in z]
        check(score(full) % (N*divisor) == 0, "odd test")
        check(any(x == y for x, y in residues(full, m)), "two-primary witness")
    check(not residues(signed(a), 4) and not residues(signed(minus), 4), "reject open path")
    return dict(prime_factors=PRIMES, free_heads=[k for k, _ in coeff],
                sum_abs=sum(abs(c) for k, c in coeff),
                signed_patterns=3**16, divisible_by_each_large_prime=[3, 1],
                counterexamples=[a, b], least_extra_divisor_mod_2_4_8=[3*p, p, p])


def raw(diff):
    """First row of the adjugate divided by the common two-part."""
    y, scale = 0, 1
    for d, f in zip(D, diff, strict=True):
        y = (d+1)*y+scale*f
        scale *= d
    z, r = divmod(y, C)
    check(r == 0, "row denominator")
    return z


def residue_path(forcing, parity=None, modulus=8):
    reachable = {k for k in range(modulus) if parity is None or k % 2 == parity}
    for d, f in zip(D, forcing, strict=True):
        reachable = {b for a in reachable for b in range(modulus)
                     if ((d+1)*a-d*b-f) % modulus == 0}
    return reachable


def records(x):
    y = advance(x)
    d = 10**(len(y)-len(x))
    gates = [(0, 0)]+[gate(x, y, d, j) for j in range(1, len(x)+1)]
    q = int(x[0])+int(x[-1])
    check(gates[-1] == ((q % 10, 1) if d == 10 else (0, 0)), "terminal")
    aligned = {(0, 0), (1, 1)} if d == 10 else {(0, 0)}
    check((y == y[::-1]) == all(g in aligned for g in gates), "mirror")
    return [(d, a, b) for a, b in zip(gates, gates[1:])]


def forced(row):
    d, (a, c), (b, e) = row
    return b-10*a+d*(10*e-c)


def digits(row, q):
    d, (a, c), (b, e) = row
    h, r = divmod(q+10*a-b, d)
    l = q+c-10*e
    if not (0 <= q <= 18 and not r and 0 <= h <= 9 and 0 <= l <= 9):
        return None
    return h+l


def possible(tape):
    """Exhaust all 19 initial sums without any determinant test."""
    hits = []
    for a in range(19):
        q = a
        for row in tape:
            q = digits(row, q)
            if q is None:
                break
        else:
            hits.append((a, q))
    return hits


def project(tape):
    check(tuple(r[0] for r in tape) == D, "phase projection")
    f = tuple(map(forced, tape))
    z = raw(f)
    start = (z+A-1)//A
    end, r = divmod(A*start-z, B)
    if r or not 0 <= end <= 18 or not residue_path(f, start % 2):
        return []
    q = start
    for row in tape:
        d, (a, c), (b, e) = row
        if not (0 <= q <= 18 and 0 <= q+10*a-b <= 9*d and 0 <= q+c-10*e <= 9):
            return []
        q = ((d+1)*q-forced(row))//d
    check(q == end, "integral projection")
    return [(start, end)]


def panels():
    def at(x, j, n):
        w = []
        for _ in range(n):
            w.append(records(x)[j])
            x = advance(x)
        return w
    a = at("10009", 2, 5)
    b = at("101010", 2, 5)
    check(a[1:] == b[:-1] and possible(b[:-1]) == [(0, 0), (1, 16)], "four")
    check(possible(a) == [(0, 0)] and possible(b) == [(1, 14)] and
          possible(a[:1]+b) == [], "five and six")
    # Sharpness for the unrestricted linear problem, before digit inequalities.
    parity = (8, 0, 0, 8, 8, 0, 8, -8, 0, 16, 8, -8, 0, 8, -16, 8, -16, 8, 8)+(0,)*34
    check(raw(parity) == 3*A and 0 in residue_path(parity) and
          not residue_path(parity, 1), "initial parity")
    eight = (0,)*34+(-20, 12, 16, 0, 0, -4)+(0,)*13
    check(raw(eight) == 0 and 0 in residue_path(eight, 0, 4) and
          not residue_path(eight, 0), "mod four too weak")
    row = [raw([int(i == j) for i in range(53)]) for j in range(53)]
    check(gcd(*row) == 1 and row[-1] == B, "primitive row")
    alphabet = [w*d for w, d in zip(row, D)]
    check(gcd(*alphabet) == 5 and 2*sum(alphabet) < 5*N, "code range")
    # Test every original position, including both sides of the centre.
    count = 0
    for key in PAIR:
        x, _ = seed([key], 18, 5, 43, False)
        seq = [x]
        for _ in range(106):
            seq.append(advance(seq[-1]))
        for t in (0, 53):
            first, last = seq[t], seq[t+53]
            windows = [records(x) for x in seq[t:t+53]]
            for i, tape in enumerate(zip(*windows)):
                expected = [(int(first[i])+int(first[-1-i]), int(last[i])+int(last[-1-i]))]
                check(expected == project(tape) == possible(tape), "block")
                count += 1
    return dict(five_step_clash=[10009, 101010], depth=2, verified_columns=count,
                mod_4_example=eight, parity_example=parity, maximum_label=sum(alphabet)//5)


def evaluate():
    check(W.endswith("0000") and W.count("1") == 21 and len(W) == 53, "phase")
    check(gcd(A, B) == gcd(K, N) == 1, "coprime")
    return dict(word=W, A=A, B=B, C=C, N=N, K=K,
                projection=panels(), two_primary=turns(), supplementary_test=threshold(),
                examples=observed(), common_input=packed())


def verify_native(exe):
    import subprocess
    result = subprocess.check_output([str(exe)], text=True).splitlines()
    coeff = coefficients()
    expected = [f"{p} {w}" for p in PRIMES[2:] for w in solutions(coeff, p)]
    check(result and result[-1] == f"leaves {3**16}" and
          sorted(result[:-1]) == sorted(expected), "native divisibility scan")


def verify_cuda(exe, data):
    import subprocess
    for mode, rows in (("pair", data["examples"]), ("bank", data["common_input"]["entries"])):
        hits = subprocess.check_output([str(exe), mode], text=True).splitlines()
        expected = [f"{r['key']} {r['sums']} {r['history']}" for r in rows]
        check(hits == expected, f"CUDA {mode} candidates")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--write", action="store_true")
    parser.add_argument("--lean", action="store_true")
    parser.add_argument("--native", type=Path)
    parser.add_argument("--cuda", type=Path)
    args = parser.parse_args()
    # Allow the 4934-digit reference and its 106 successors.
    if hasattr(sys, "set_int_max_str_digits") and 0 < sys.get_int_max_str_digits() < 5100:
        sys.set_int_max_str_digits(5100)
    data = evaluate()
    if args.native:
        verify_native(args.native)
    if args.cuda:
        verify_cuda(args.cuda, data)
    store(REPORT, data, args.write)
    print("Checked two real crossings, ten strips, 2048 turn patterns and both large primes.")
    if args.lean:
        with TemporaryDirectory() as work:
            replay(args.write, Path(work))


if __name__ == "__main__":
    main()
