"""Independent raw-column, affine-compression and arithmetic certificate audit.

No producer arithmetic is imported. Three-edge words are also enumerated
directly, independently of the subset-sum representation.
"""

from collections import Counter
from fractions import Fraction as F
from functools import lru_cache
from hashlib import sha256
from itertools import product
import gzip
import json
from math import gcd, isqrt
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
BITS = tuple(product((0, 1), repeat=8))
LOOP = (0, 0, 0, 0, 1, 1, 0, 0)
FIRST = tuple((0, g, 0, f, 1, e, 0, h) for g, f, e, h in product((0, 1), repeat=4))


def digest(value):
    return sha256((json.dumps(value, separators=(",", ":"))+"\n").encode()).hexdigest()


def add(*rows):
    return tuple(sum(xs) for xs in zip(*rows))


def scale(k, row):
    return tuple(k*x for x in row)


def free_cells(length, parity):
    groups = [[(0, i)] for i in (1, 3, 5, 7)]
    groups += [[(depth, i)] for depth in range(1, length-1) for i in range(8)]
    last = [(0, 1), (2, 3), (4,), (5,), (6,), (7,)] if parity == "odd" else [(4, 5), (6, 7)]
    return groups + [[(length-1, i) for i in indices] for indices in last]


def symbolic_columns(length, parity):
    """Propagate formal affine bit expressions through the original columns.

    Coordinates are p,t, then b times (1,bit_0,...), then (1,bit_0,...).
    The expression space has no carry-bit products. This implements the
    inductive affineness proof rather than inferring it from bit samples.
    """
    cells = free_cells(length, parity)
    number, offset = len(cells), 3+len(cells)
    size = 2+2*(number+1)
    def unit(i):
        return tuple(F(int(j == i)) for j in range(size))
    def carry(value, base=False):
        # A carry is (constant, optional variable index).
        const, variable = value
        start = 2 if base else offset
        return add(scale(const, unit(start)), unit(start+1+variable) if variable is not None else (F(0),)*size)
    path = [[(0, None) for _ in range(8)] for _ in range(length)]
    path[0][4] = (1, None)
    for i, group in enumerate(cells):
        for depth, bit in group:
            path[depth][bit] = (0, i)
    if parity == "even":
        path[-1][:4] = [path[-2][j] for j in (1, 0, 3, 2)]
    p, t, old = unit(0), unit(1), [(x, None) for x in LOOP]
    for new in path:
        cl, cr, dl, dr, el, er, hl, hr = old
        cnl, cnr, dnl, dnr, enl, enr, hnl, hnr = new
        sy = add(p, carry(hnl, True), scale(-1, carry(hl)))
        high = add(sy, carry(hnr), scale(-1, carry(hr, True)))
        low = scale(F(1, 4), add(sy, scale(-4, high), scale(-2, t),
            scale(2, carry(cnl, True)), scale(2, carry(cr, True)), scale(2, carry(dnl, True)),
            carry(enl, True), carry(er, True), scale(-2, carry(cl)), scale(-2, carry(cnr)),
            scale(-2, carry(dl)), scale(-1, carry(el)), scale(-1, carry(enr))))
        zl = add(low, high, carry(cl), scale(-1, carry(cnl, True)))
        zr = add(low, high, carry(cnr), scale(-1, carry(cr, True)))
        t = add(zl, zr, carry(dnr), scale(-1, carry(dr, True)))
        p, old = low, new
    if parity == "odd":
        residual = add(scale(4, t), scale(-1, p), scale(2, carry(old[4])), carry(old[6]),
                       scale(-2, carry(old[5], True)), scale(-1, carry(old[7], True)))
    else:
        residual = add(p, scale(-1, high))
    numerator = scale(4**length, residual)
    assert all(x.denominator == 1 for x in numerator)
    numerator = tuple(map(int, numerator))
    baseline = (numerator[0], numerator[1], numerator[2], numerator[offset])
    increments = [(numerator[3+i], numerator[offset+1+i]) for i in range(number)]
    return cells, baseline, increments


@lru_cache(None)
def raw_translation(old, new):
    """Obtain translations by solving original scalar digit columns at p=t=0."""
    cl, cr, dl, dr, el, er, hl, hr = old
    cnl, cnr, dnl, dnr, enl, enr, hnl, hnr = new
    answer = []
    for base, one in ((1, 0), (0, 1)):
        sy = hnl*base-hl*one
        high = sy+hnr*one-hr*base
        low4 = sy-4*high+(2*(cnl+cr+dnl)+enl+er)*base-(2*(cl+cnr+dl)+el+enr)*one
        image4 = 2*low4+8*high+4*(cl+cnr+dnr)*one-4*(cnl+cr+dr)*base
        answer.append((low4, image4))
    return answer[0]+answer[1]


def direct_form(path, parity):
    final = path[-1]
    if parity == "odd":
        a, c, d, e = -1, 4, -2*final[5]-final[7], 2*final[4]+final[6]
        tail = path
    else:
        old = path[-2]
        u, _, v, _ = raw_translation(old, final)
        a, c, d, e = -7, -2, u-4*final[6]+4*old[7], v+4*old[6]-4*final[7]
        tail = path[:-1]
    for i in range(len(tail)-1, -1, -1):
        u, v, w, z = raw_translation(tail[i-1] if i else LOOP, tail[i])
        a, c, d, e = -3*a+2*c, -2*a-4*c, a*u+c*v+4*d, a*w+c*z+4*e
    return a, c, d, e


def direct_three(parity):
    counts = Counter()
    for first in FIRST:
        for middle in BITS:
            if parity == "odd":
                terminals = ((c, c, d, d, e, f, g, h) for c, d, e, f, g, h in product((0, 1), repeat=6))
            else:
                terminals = ((middle[1], middle[0], middle[3], middle[2], e, e, h, h) for e, h in product((0, 1), repeat=2))
            for final in terminals:
                a, c, d, e = direct_form((first, middle, final), parity)
                counts[d, e] += 1
    return counts


def compressed_counts(baseline, increments):
    counts, sizes = Counter({baseline[2:]: 1}), []
    for shift in increments:
        following = Counter(counts)
        following.update({(d+shift[0], e+shift[1]): count for (d, e), count in counts.items()})
        counts = following
        sizes.append(len(counts))
    return counts, sizes


def chain_limit(base):
    if base < 2 or base % 16 != 2:
        return None
    value, order = 8*base*base+29*base+38, 0
    while value % 2 == 0:
        order += 1
        value //= 2
    return (order-4)//2


def initial_pairs(form):
    a, c, d, e = form
    return [(a+10*c+16*d, -2*a-4*c+16*e),
            (9*a+26*c+64*d, -18*a-52*c+64*e),
            (49*a+170*c+256*d, 30*a-84*c+256*e)]


def extend_pairs(initial, minimum=-5, maximum=8):
    values = {i: tuple(map(F, pair)) for i, pair in enumerate(initial)}
    for n in range(3, maximum+1):
        values[n] = tuple(-3*values[n-1][j]+12*values[n-2][j]+64*values[n-3][j] for j in (0, 1))
    for n in range(-1, minimum-1, -1):
        values[n] = tuple((values[n+3][j]+3*values[n+2][j]-12*values[n+1][j])/64 for j in (0, 1))
    return values


def norm_and_conic(form, common=1):
    a, c, d, e = form
    h, j, k = 4*a*a+2*a*c+4*c*c, 15*d+2*a+8*c, 15*e-2*a-8*c
    polynomial = (8*(j*j-h), 16*j*k-29*h, 8*k*k-38*h)
    conic = [8550*common**2, -6525*common**2, 1800*common**2,
             240*(-76*j+29*k)*common, 240*(29*j-16*k)*common,
             256*(38*j*j-29*j*k+8*k*k)-3000*h]
    content = gcd(*conic)
    return polynomial, [x//content for x in conic]


@lru_cache(None)
def signed_divisors(value):
    values = set()
    for divisor in range(1, isqrt(value)+1):
        if value % divisor == 0:
            values.update((divisor, -divisor, value//divisor, -value//divisor))
    return values


def admissible_candidate(pair, n, bound=None):
    c, d = pair
    assert c and c.denominator == d.denominator == 1
    base = -d/c
    if base.denominator != 1 or base < 2 or (bound is not None and base > bound):
        return None
    base = int(base)
    maximum = chain_limit(base)
    return (n, base) if maximum is not None and n <= maximum else None


def numeric_edge(p, t, old, new, base):
    cl, cr, dl, dr, el, er, hl, hr = old
    cnl, cnr, dnl, dnr, enl, enr, hnl, hnr = new
    sy = p+base*hnl-hl
    high = sy-base*hr+hnr
    low4 = sy-4*high-2*t+base*(2*(cnl+cr+dnl)+enl+er)-(2*(cl+cnr+dl)+el+enr)
    if low4 % 4:
        return None
    low = low4//4
    zl, zr = low+high+cl-base*cnl, low+high+cnr-base*cr
    fl, fr = zl+zr+dl-base*dnl, zl+zr+dnr-base*dr
    yl, yr = fl+t+el-base*enl, fl+t+enr-base*er
    if any(x < 0 or x >= base for x in (low, high, zl, zr, fl, fr, yl, yr)):
        return None
    assert yl+yr+hl == p+base*hnl
    assert yl+yr+hnr == high+base*hr
    even = (new[:4] == (cr, cl, dr, dl) and enl == enr and hnl == hnr and low == high)
    middle = 2*fr+enl-base*enr
    odd = (cnl == cnr and dnl == dnr and 0 <= middle < base and 2*middle+hnl-base*hnr == low)
    return (low, fr, new), high, odd, even


def hierarchy_state(base, n):
    assert chain_limit(base) is not None and n <= chain_limit(base)
    p, t = (base-2)//16, (5*base-2)//8
    for _ in range(n):
        edge = numeric_edge(p, t, LOOP, LOOP, base)
        assert edge is not None
        p, t, _ = edge[0]
    return p, t


def reverse_fixed(value, base, width):
    assert 0 <= value < base**width
    answer = 0
    for _ in range(width):
        value, digit = divmod(value, base)
        answer = answer*base+digit
    assert value == 0
    return answer


def verify_witness(witness, n, suffix, parity):
    base = witness["base"]
    p, t, old = (base+2)//4, (base-2)//2, (1, 0, 0, 0, 1, 1, 1, 0)
    low, high = [p], []
    for new in [LOOP]*(n+1)+[tuple(map(int, word)) for word in suffix]:
        edge = numeric_edge(p, t, old, new, base)
        assert edge is not None
        (p, t, old), hi, odd, even = edge
        low.append(p)
        high.append(hi)
    assert odd if parity == "odd" else even
    digits = high+list(reversed(low if parity == "odd" else low[:-1]))
    assert digits == witness["digits_most_first"] and len(digits) == witness["width"]
    value = 0
    for digit in digits:
        value = value*base+digit
    assert str(value) == witness["value"]
    initial, width, stages = value, len(digits), []
    for current_width in (width, width+1):
        central = value+base*reverse_fixed(value, base, current_width)+(base-1)-base**current_width
        image = central+reverse_fixed(central, base, current_width+1)+1
        assert 0 <= image < base**(current_width+1)
        stages.append({"central_value": str(central), "image_value": str(image)})
        value = image
    assert stages == witness["stages"]
    assert value == (base-1)*base**(width+1)+base*initial


def numeric_frontier(saved):
    length, n, base = saved["length"], saved["n"], saved["base"]
    p, t = hierarchy_state(base, n)
    frontier, accepted, layers = {(p, t, LOOP): ()}, [], []
    for depth in range(1, length+1):
        following, edge_count = {}, 0
        for (p, t, old), path in sorted(frontier.items()):
            for new in FIRST if depth == 1 else BITS:
                edge = numeric_edge(p, t, old, new, base)
                if edge is None:
                    continue
                state, _, odd, even = edge
                edge_count += 1
                next_path = path+("".join(map(str, new)),)
                following.setdefault(state, next_path)
                if depth == length:
                    for parity, ok in (("odd", odd), ("even", even)):
                        if ok:
                            accepted.append((list(next_path), parity))
        records = [[p, t, list(bits)] for p, t, bits in sorted(following)]
        layers.append({"depth": depth, "states": len(following), "edges": edge_count,
                       "frontier_sha256": digest(records)})
        frontier = following
    assert layers == saved["layers"]
    assert accepted == [(row["suffix"], row["parity"]) for row in saved["accepted"]]
    for row in saved["accepted"]:
        assert (row["length"], row["n"], row["base"], row["accepted"]) == (length, n, base, True)
        verify_witness(row["integer_witness"], n, row["suffix"], row["parity"])


def verify_short_prerequisite():
    """Check both inherited source maps and replay both old binary cores."""
    names = ("results/dyadic_short_suffixes.json", "results/dyadic_short_suffixes_validation.json")
    old, validation = [json.loads((ROOT/name).read_text()) for name in names]
    bindings = {}
    for report in (old, validation):
        for name, expected in report["source_sha256"].items():
            assert sha256((ROOT/name).read_bytes()).hexdigest() == expected, name
            if name in bindings:
                assert bindings[name] == expected
            bindings[name] = expected
    assert old["status"] == "all_index_two_edge_suffix_classification_certified"
    assert old["maximum_suffix_edges"] == 2
    assert old["hierarchy_index_cutoff"] is None and old["base_cutoff"] is None
    assert validation["status"] == "independent_all_index_short_suffix_validation_passed"
    assert validation["integer_core_witnesses"] == 2
    expected = [(0, 2, ["00001100"], "even", "0001"),
                (0, 2, ["00011100", "00111101"], "odd", "0010001")]
    assert len(old["accepted"]) == len(expected)
    for row, (n, base, suffix, parity, digits) in zip(old["accepted"], expected):
        assert (row["repetitions"], row["base"], row["suffix"], row["parity"], row["accepted"]) == (n, base, suffix, parity, True)
        assert row["integer_witness"]["base"] == base
        assert "".join(map(str, row["integer_witness"]["digits_most_first"])) == digits
        verify_witness(row["integer_witness"], n, suffix, parity)
    return {"source_bound_reports": list(names), "distinct_nested_source_bindings_checked": len(bindings),
            "replayed_binary_witnesses": len(expected)}


def validate(path=None, write_result=True):
    source = path or ROOT/"results/dyadic_four_suffixes.json.gz"
    data = json.loads(gzip.decompress(source.read_bytes()))
    for name, expected in data["sources_sha256"].items():
        assert sha256((ROOT/name).read_bytes()).hexdigest() == expected, name
    assert data["status"] == "all_index_four_edge_suffix_classification_certified"
    assert data["new_suffix_lengths"] == [3, 4] and data["hierarchy_index_cutoff"] is None and data["base_cutoff"] is None
    assert data["norm_row_order"] == ["d", "e", "word_count", "maximum_base"]
    assert data["conic_row_order"] == ["d", "e", "word_count", "canonical_pair_common_factor", "primitive_odd_constant", "excluding_orbit_ids", "target_anchor_pairs"]
    assert data["candidate_row_order"] == ["length", "parity", "d", "e", "word_count", "n", "base"]
    # T^3 identity and the three residue classes prove a unit derivative
    # at EVERY integer anchor, including indices before a positive anchor.
    t = [[0, 1, 0], [0, 0, 1], [64, 12, -3]]
    def mm(a, b):
        return [[sum(a[i][k]*b[k][j] for k in range(3)) for j in range(3)] for i in range(3)]
    lift = [[21, 4, -1], [-64, 9, 7], [448, 20, -12]]
    assert mm(mm(t, t), t) == [[int(i == j)+3*lift[i][j] for j in range(3)] for i in range(3)]
    orbits, states_total = data["complete_modular_orbits"], 0
    orbit_residues = []
    for orbit in orbits:
        modulus, states = orbit["modulus"], orbit["states"]
        assert 0 < len(states) <= 10000 and len(set(map(tuple, states))) == len(states)
        assert orbit["closing_state"] == states[0]
        for before, after in zip(states, states[1:]+states[:1]):
            assert len(before) == 3 and all(0 <= x < modulus for x in before)
            assert after == [before[1], before[2], (64*before[0]+12*before[1]-3*before[2]) % modulus]
        orbit_residues.append({state[0] for state in states})
        states_total += len(states)
    candidates, numeric_triples, batch_checks = [], set(), []
    direct_cases, total_forms, total_words, anchors_checked = 0, 0, 0, 0
    for saved, expected_key in zip(data["batches"], ((3, "odd"), (3, "even"), (4, "odd"), (4, "even"))):
        length, parity = saved["length"], saved["parity"]
        assert (length, parity) == expected_key
        cells, baseline, increments = symbolic_columns(length, parity)
        assert saved["free_bit_groups"] == [[list(cell) for cell in group] for group in cells]
        assert saved["baseline_form"] == list(baseline)
        assert saved["offset_increments"] == [list(x) for x in increments]
        counts, sizes = compressed_counts(baseline, increments)
        assert sizes == saved["prefix_distinct_form_counts"]
        assert len(counts) == saved["distinct_forms"] and sum(counts.values()) == saved["word_parity_cases"] == 2**len(cells)
        if length == 3:
            direct = direct_three(parity)
            assert direct == counts
            direct_cases += sum(direct.values())
        rows = saved["norm_bound_rows"]+saved["conic_rows"]
        assert len(rows) == len(counts) and len({(r[0], r[1]) for r in rows}) == len(rows)
        ordered = [[d, e, count] for (d, e), count in sorted(counts.items())]
        assert digest(ordered) == saved["ordered_forms_sha256"]
        assert sorted([row[:3] for row in rows]) == ordered
        a, c = baseline[:2]
        assert (a % 3, c % 3) == (2, 1)
        bounds = saved["norm_bound_rows"]
        maximum_base = max(row[3] for row in bounds)
        assert maximum_base == saved["maximum_norm_base"]
        limits = [[base, chain_limit(base)] for base in range(2, maximum_base+1, 16)]
        assert limits == saved["norm_base_chain_limits"]
        maximum_n = max(n for _, n in limits)
        assert maximum_n == saved["maximum_norm_hierarchy_index"]
        for d, e, count, bound in bounds:
            form = (a, c, d, e)
            assert (d+e) % 3 == 0 and bound <= maximum_base
            polynomial, _ = norm_and_conic(form)
            qa, qb, qc = polynomial
            x = bound+1
            assert qa > 0 and qa*x*x+qb*x+qc > 0 and 2*qa*x+qb > 0
            # Only positive n are needed here, so avoid rational allocations
            # while checking every norm-bounded canonical form.
            pairs = initial_pairs(form)
            while len(pairs) <= maximum_n:
                pairs.append(tuple(-3*pairs[-1][j]+12*pairs[-2][j]+64*pairs[-3][j] for j in (0, 1)))
            for n in range(maximum_n+1):
                cn, dn = pairs[n]
                assert cn % 2
                if dn % cn:
                    continue
                base = -dn//cn
                limit = chain_limit(base)
                if 2 <= base <= bound and limit is not None and n <= limit:
                    candidates.append([length, parity, d, e, count, n, base])
                    numeric_triples.add((length, n, base))
        for d, e, count, common, odd_constant, used, hits in saved["conic_rows"]:
            form = (a, c, d, e)
            raw_pairs = initial_pairs(form)
            assert common == gcd(*(x for pair in raw_pairs for x in pair)) and common % 2 and common % 3
            pairs = [tuple(x//common for x in pair) for pair in raw_pairs]
            polynomial, conic = norm_and_conic(form, common)
            assert polynomial[0] <= 0
            z = abs(conic[-1])
            assert z and z % 3
            while z % 2 == 0:
                z //= 2
            assert z == odd_constant
            values = extend_pairs(pairs)
            for n in range(3):
                cn, dn = values[n]
                scale_n = 4**n
                terms = (cn*cn, cn*dn, dn*dn, cn*scale_n, dn*scale_n, scale_n*scale_n)
                assert sum(x*y for x, y in zip(conic, terms)) == 0
                assert (pairs[n][0]*common-(d-n)) % 3 == 0
            remaining = set(signed_divisors(z))
            assert len(used) == len(set(used))
            for orbit_id in used:
                orbit = orbits[orbit_id]
                modulus = orbit["modulus"]
                assert orbit["states"][0] == [pair[0] % modulus for pair in pairs]
                following = {target for target in remaining if target % modulus in orbit_residues[orbit_id]}
                assert following < remaining
                remaining = following
            assert [hit[0] for hit in hits] == sorted(remaining)
            for target, anchor in hits:
                assert -5 <= anchor <= 6
                vector = [values[anchor+j][0] for j in range(3)]
                assert vector[0] == target and all(x.denominator == 1 for x in vector)
                derivative = sum(lift[0][j]*vector[j] for j in range(3))
                assert derivative.denominator == 1 and derivative % 3
                # Universal residue identity proves the same unit condition
                # at all earlier indices, not just at this saved anchor.
                assert (int(derivative)*common) % 3 == 1
                assert target % 3 == ((d-anchor)*pow(common, -1, 3)) % 3
                anchors_checked += 1
                if anchor >= 0:
                    candidate = admissible_candidate(values[anchor], anchor)
                    if candidate is not None:
                        n, base = candidate
                        candidates.append([length, parity, d, e, count, n, base])
                        numeric_triples.add((length, n, base))
        total_forms += len(counts)
        total_words += sum(counts.values())
        batch_checks.append({"length": length, "parity": parity, "forms": len(counts),
                             "word_parity_cases": sum(counts.values()), "maximum_norm_base": maximum_base})
        print(json.dumps(batch_checks[-1]), flush=True)
    assert len(data["batches"]) == 4
    assert total_forms == 770976 and total_words == 71581696 and direct_cases == 278528
    assert sorted(candidates) == data["numeric_candidate_forms"]
    assert sorted(numeric_triples) == [(r["length"], r["n"], r["base"]) for r in data["numeric_frontiers"]]
    for frontier in data["numeric_frontiers"]:
        numeric_frontier(frontier)
    accepted = [row for frontier in data["numeric_frontiers"] for row in frontier["accepted"]]
    assert accepted == data["new_accepted"]
    assert [(r["length"], r["n"], r["base"], r["parity"]) for r in accepted] == [(4, 0, 2, "even"), (4, 1, 2, "odd")]
    assert ["".join(map(str, r["integer_witness"]["digits_most_first"])) for r in accepted] == ["0010010001", "0001001010001"]
    sharp = data["sharp_nonbinary_suffix_lower_bound"]
    assert (sharp["minimum_edges"], sharp["achieving_n"], sharp["achieving_base"], sharp["witness"]["accepted"]) == (5, 0, 27026, True)
    verify_witness(sharp["witness"]["integer_witness"], 0,
                   ["01001001", "11010010", "10110001", "00110111", "00111111"], "odd")
    # The older source-bound certificate supplies the zero-to-two-edge
    # classification; additionally replay its two positive witnesses here.
    prerequisite = verify_short_prerequisite()
    budget = data["budgets"]
    assert budget["maximum_suffix_edges"] == 4 and budget["modular_orbit_cap"] == 10000
    assert budget["integer_anchor_range"] == [-5, 6] and budget["no_incomplete_orbit_used"]
    assert not budget["all_carry_words_enumerated_individually"]
    assert budget["attempted_moduli"] == [8, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139]
    assert all(orbit["modulus"] in budget["attempted_moduli"] for orbit in orbits)
    paths = ["results/dyadic_four_suffixes.json.gz", "scripts/validate_dyadic_four_suffixes.py",
             "docs/dyadic-four-suffixes.md", "tests/test_dyadic_four_suffixes_independent.py",
             "results/dyadic_short_suffixes.json", "results/dyadic_short_suffixes_validation.json"]
    result = {"status": "independent_all_index_four_edge_suffix_classification_checks_passed",
              "imports_producer_arithmetic": False, "formal_affine_bit_maps": 4,
              "directly_enumerated_three_edge_cases": direct_cases, "compressed_forms": total_forms,
              "covered_word_parity_cases": total_words, "batches": batch_checks,
              "complete_modular_orbits": len(orbits), "complete_modular_states": states_total,
              "exact_anchor_checks": anchors_checked, "numeric_candidate_forms": len(candidates),
              "complete_numeric_frontiers": len(data["numeric_frontiers"]), "new_binary_witnesses": 2,
              "inherited_short_suffix_prerequisite": prerequisite, "total_binary_witnesses_replayed": 4,
              "sharp_nonbinary_minimum_suffix_edges": 5,
              "scope": "All legal hierarchy indices and all integer bases; suffix length at most four, with the older source-bound zero-to-two theorem as a prerequisite. The length-five nonbinary witness proves sharpness, not an all-length classification.",
              "sources_sha256": {name: sha256((ROOT/name).read_bytes()).hexdigest() for name in paths}}
    if write_result:
        (ROOT/"results/dyadic_four_suffixes_validation.json").write_text(json.dumps(result, indent=2)+"\n")
    print(json.dumps({key: value for key, value in result.items() if key not in ("sources_sha256", "batches", "scope")}), flush=True)
    return result


if __name__ == "__main__":
    validate()
