"""Replay every controlled insertion using independent Fraction edge domains.

The production affine/domain classes and pumping routines are not imported.
Every saved fixed-edge case is recomputed, and the entire template inventory
is independently reconstructed and replayed against those checked cases.
"""

from collections import Counter, defaultdict
from fractions import Fraction as F
from functools import lru_cache
from hashlib import sha256
import gzip
import json
from math import gcd, lcm
from pathlib import Path

from validate_base2906_carry_structure import (
    add, affine, edge, integer_return, record, restrict, saved_domain, scale,
)
from validate_core_carry_pumping import Linear, matrix_multiply, product_coefficients

ROOT = Path(__file__).resolve().parents[1]


def state_key(raw):
    return tuple(raw["low_digit"]), tuple(raw["high_image_digit"]), tuple(raw["carries"])


def integer_state(state, base):
    p, t, bits = state
    values = [a*base+c for a, c in (affine(p), affine(t))]
    assert all(v.denominator == 1 for v in values)
    return tuple(map(int, values))+bits


def odd_accept(state, domain):
    p, t, bits = state
    p, t = affine(p), affine(t)
    if bits[0] != bits[1] or bits[2] != bits[3]:
        return None
    middle = add(scale(2, t), (F(-bits[5]), F(bits[4])))
    center = add(scale(2, middle), scale(-1, p), (F(-bits[7]), F(bits[6])))
    return restrict(domain, [middle], center)


def independent_free_edge(p, t, old, new):
    cl, cr, dl, dr, el, er, hl, hr = old
    cnl, cnr, dnl, dnr, enl, enr, hnl, hnr = new
    base = Linear((0, 0, 1, 0))
    sy = p-hl+base*hnl
    high = sy+hnr-base*hr
    low = (sy-4*high-2*t+base*(2*(cnl+cr+dnl)+enl+er)
           -2*(cl+cnr+dl)-el-enr)/4
    zl, zr = low+high+cl-base*cnl, low+high+cnr-base*cr
    return low, zl+zr+dnr-base*dr, high


def verify_norm(row):
    p, t, base = Linear((1, 0, 0, 0)), Linear((0, 1, 0, 0)), Linear((0, 0, 1, 0))
    bits = tuple(row["initial_state"]["carries"])
    pp, tt, _ = independent_free_edge(p, t, bits, bits)
    fp, ft = [Linear((0, 0, *map(F, pair))) for pair in row["fixed_point_coefficients_b_one"]]
    assert pp[0] == F(-3, 4) and pp[1] == F(-1, 2)
    assert tt[0] == F(1, 2) and tt[1] == -1
    assert fp == fp*pp[0]+ft*pp[1]+Linear((0, 0, *pp[2:]))
    assert ft == fp*tt[0]+ft*tt[1]+Linear((0, 0, *tt[2:]))
    z = row["initial_state"]
    u0, v0 = [tuple(a-b for a, b in zip(affine(z[name]), fixed[2:]))
              for name, fixed in (("low_digit", fp), ("high_image_digit", ft))]
    q0 = [4*a-2*b+4*c for a, b, c in zip(product_coefficients(u0, u0),
          product_coefficients(u0, v0), product_coefficients(v0, v0))]
    assert list(map(str, q0)) == row["initial_norm_coefficients_b2_b_one"]
    x, y = p, t
    for word in row["suffix"]:
        nxt = tuple(map(int, word))
        x, y, high = independent_free_edge(x, y, bits, nxt)
        bits = nxt
    center = 4*y-x+2*bits[4]+bits[6]-base*(2*bits[5]+bits[7]) if row["parity"] == "odd" else x-high
    assert list(map(str, center)) == row["suffix_center_coefficients_p_t_b_one"]
    offset = (fp*center[0]+ft*center[1]+Linear((0, 0, *center[2:])))[2:]
    dual = (4*center[0]**2+2*center[0]*center[1]+4*center[1]**2)/15
    polynomial = [a-dual*b for a, b in zip(product_coefficients(offset, offset), q0)]
    assert list(map(str, offset)) == row["centered_offset_coefficients_b_one"]
    assert str(dual) == row["dual_norm"]
    assert list(map(str, polynomial)) == row["necessary_nonpositive_polynomial_b2_b_one"]
    bound = row["necessary_maximum_base"]
    if row["finite_divisor_identity_375"]:
        assert q0 == [F(1, 15), F(29, 120), F(19, 60)]
        assert offset == (0, 0) and bound == 9
        if tuple(z["carries"]) == tuple(map(int, "00001100")):
            assert center[0]/center[1] == F(7, 2)
            assert fp[2:] == (F(2, 15), F(-2, 15))
        else:
            assert tuple(z["carries"]) == tuple(map(int, "11000000"))
            assert center[1]/center[0] == -4
            assert ft[2:] == (F(2, 15), F(-2, 15))
        assert [32*8-16**2, 32*45-2*16*45, 32*75-45**2] == [0, 0, 375]
    elif bound is not None:
        a, b, c = polynomial
        n = bound+1
        assert a > 0 and a*n*n+b*n+c > 0 and 2*a*n+b > 0
    else:
        assert polynomial[0] <= 0


def verify_recurrences(report, source):
    records = report["new_base_recurrences"]
    for name, row in records.items():
        source_row = source["accepting_paths"][row["source_row"]]
        path = [tuple(s["carries"]) for s in source_row["symbolic_state_path"]]
        depth = row["insertion_depth"]
        initial = source_row["symbolic_state_path"][depth]
        p, t = [Linear((0, 0, *affine(initial[field]))) for field in ("low_digit", "high_image_digit")]
        denominator = 16384 if name == "27026" else 65536
        computed = []
        for n in range(33):
            x, y, bits = p, t, path[depth]
            for nxt in path[depth+1:]:
                x, y, _ = independent_free_edge(x, y, bits, nxt)
                bits = nxt
            center = 4*y-x+2*bits[4]+bits[6]-Linear((0, 0, 1, 0))*(2*bits[5]+bits[7])
            computed.append([int(center[k]*denominator*4**n) for k in (2, 3)])
            assert all(center[k]*denominator*4**n == computed[-1][k-2] for k in (2, 3))
            p, t, _ = independent_free_edge(p, t, path[depth], path[depth])
        assert computed == row["terms_zero_through_32"]
        assert [n for n, (c, d) in enumerate(computed) if c and d % c == 0] == [0]
    # A denominator-cleared homogeneous matrix gives an identity of
    # operators, proving each recurrence at every index.
    eye = [[F(int(i == j)) for j in range(3)] for i in range(3)]
    for name, k, twice_j in (("27026", 2, 4), ("51326", 7, 2)):
        mat = [[F(-3), F(-2), F(k)], [F(2), F(-4), F(twice_j)], [F(0), F(0), F(4)]]
        square = matrix_multiply(mat, mat)
        cube = matrix_multiply(square, mat)
        assert all(cube[i][j]+3*square[i][j]-12*mat[i][j]-64*eye[i][j] == 0
                   for i in range(3) for j in range(3))
        if name == "51326":
            second = [[square[i][j]+7*mat[i][j]+16*eye[i][j] for j in range(3)] for i in range(3)]
            assert matrix_multiply([[-1, 4, -1]], second) == [[0, 0, 0]]
            assert records[name]["recurrence_coefficients_newest_first"] == [-7, -16]
        else:
            assert records[name]["recurrence_coefficients_newest_first"] == [-3, 12, 64]

    large = records["51326"]
    (c0, d0), (c1, d1) = large["initial_pairs"]
    wronskian, norm = c0*d1-c1*d0, c1*c1+7*c0*c1+16*c0*c0
    assert wronskian == large["wronskian_at_zero"] == -2**19*5*11*101
    assert norm == large["quadratic_norm_at_zero"] == 2**19*6137
    assert norm % 101 == 72 and pow(72, 50, 101) == 100
    assert c0 % 8 == c1 % 8 == 7
    divisors = [d for d in range(1, 56) if 55 % d == 0]
    assert sorted(d for x in divisors for d in (x, -x) if d % 8 == 7) == [-1, 55]
    assert large["all_index_necessary_center_numerators"] == [-1, 55]
    # Polynomial identities certify the norm and Wronskian update:
    # N(y,-7y-16x)=16N(x,y), det[[y,z],[-7y-16x,-7z-16w]]=16 det[[x,w],[y,z]].
    assert [256, 112, 16] == [16*v for v in (16, 7, 1)]

    small = records["27026"]
    # Invert the two initial centered coefficient columns exactly.
    t0 = [[F(-17, 240), F(1, 120)], [F(11, 120), F(17, 60)]]
    inv = [[F(-68, 5), F(2, 5)], [F(22, 5), F(17, 5)]]
    assert matrix_multiply(t0, inv) == [[1, 0], [0, 1]]
    qinv = [[F(4, 15), F(1, 15)], [F(1, 15), F(4, 15)]]
    a = [[F(-3, 4), F(-1, 2)], [F(1, 2), F(-1)]]
    assert matrix_multiply(matrix_multiply(a, qinv), list(zip(*a))) == qinv
    l0 = [F(23216), F(53536)]
    assert matrix_multiply(matrix_multiply([l0], qinv), [[v] for v in l0]) == [[4*16384**2]]
    # Expand dual norm of ((C+3264E),(D-11664E))*T0^-1.
    r0 = [inv[0][0], inv[1][0], 3264*inv[0][0]-11664*inv[1][0]]
    r1 = [inv[0][1], inv[1][1], 3264*inv[0][1]-11664*inv[1][1]]
    pairs = [(0, 0), (0, 1), (1, 1), (0, 2), (1, 2), (2, 2)]
    coefficients = []
    for i, j in pairs:
        coefficient = 4*r0[i]*r0[j]+4*r1[i]*r1[j]+r0[i]*r1[j]+r1[i]*r0[j]
        if i != j:
            coefficient *= 2
        if i == j == 2:
            coefficient -= 60*16384**2
        coefficients.append(coefficient)
    den = lcm(*(v.denominator for v in coefficients))
    integers = [int(v*den) for v in coefficients]
    common = gcd(*integers)
    assert [v//common for v in integers] == small["conic_coefficients"] == [38, -29, 8, 586320, -281280, 1758438400]
    assert integers[-1] != 0 and 1758438400 == 2**10*5**2*149*461
    assert 586320 % 5 == -281280 % 5 == 0 and 1758438400 % 125 != 0
    # Exhaust the complete closed mod-149 dual-row orbit, not a prefix of it.
    current, residues = (23216 % 149, 53536 % 149), []
    initial = current
    for saved in small["normalized_dual_row_mod149_period"]:
        assert saved["dual_row"] == list(current)
        c = (current[0]*(-17)*pow(240, -1, 149)+current[1]*11*pow(120, -1, 149)-3264) % 149
        assert saved["normalized_C"] == c != 0
        residues.append(c)
        current = ((-3*current[0]+2*current[1])*pow(4, -1, 149) % 149,
                   (-2*current[0]-4*current[1])*pow(4, -1, 149) % 149)
    assert len(residues) == 25 and current == initial
    assert len({tuple(r["dual_row"]) for r in small["normalized_dual_row_mod149_period"]}) == 25
    assert all(c % 8 == 7 for c, _ in small["initial_pairs"])
    divisors = [d for d in range(1, 2306) if 2305 % d == 0]
    assert sorted(d for x in divisors for d in (x, -x) if d % 8 == 7) == [-2305, -1]
    assert small["all_index_necessary_center_numerators"] == [-1, -2305]


def main():
    report = json.loads((ROOT/"results/width15_carry_pumping.json").read_text())
    for name, digest in report["source_sha256"].items():
        assert sha256((ROOT/name).read_bytes()).hexdigest() == digest, name
    audit = json.loads(gzip.decompress((ROOT/report["compact_audit"]).read_bytes()))
    checked = {}
    successes, failures = 0, 0
    for item in audit["edge_cases"]:
        state, domain, nxt = state_key(item["source_state"]), saved_domain(item["source_domain"]), tuple(item["next_carries"])
        p, t, old = state
        digits = edge(affine(p), affine(t), old, nxt)
        target_domain = restrict(domain, list(digits.values()))
        key = state, domain, nxt
        assert key not in checked
        if target_domain is None:
            assert "failure" in item
            saved = item["failure"]
            assert record(digits[saved["failed_expression"]]) == saved["affine_expression"]
            checked[key] = None
            failures += 1
        else:
            out = item["output"]
            target = tuple(record(digits["low_core_digit"])), tuple(record(digits["f_high"])), nxt
            assert state_key(out["state"]) == target
            assert saved_domain(out["domain"]) == target_domain
            assert out["low"] == list(target[0]) and out["high"] == record(digits["high_core_digit"])
            even = None
            if (nxt[:2] == (old[1], old[0]) and nxt[2:4] == (old[3], old[2])
                    and nxt[4] == nxt[5] and nxt[6] == nxt[7]):
                even = restrict(target_domain, [], add(digits["low_core_digit"], scale(-1, digits["high_core_digit"])))
            assert even == (saved_domain(out["even_domain"]) if out["even_domain"] else None)
            checked[key] = target, target_domain, even
            successes += 1

    source = json.loads((ROOT/"results/parametric_core_layers_width15.json").read_text())
    graph, paths = defaultdict(set), []
    for row in source["accepting_paths"]:
        path = tuple(tuple(s["carries"]) for s in row["symbolic_state_path"])
        paths.append(path)
        for u, v in zip(path, path[1:]):
            graph[u].add(v)
            graph[v]
    expected_edges = [["".join(map(str, u)), "".join(map(str, v))]
                      for u in sorted(graph) for v in sorted(graph[u])]
    assert expected_edges == report["catalogue"]["edges"]
    # Enumerate elementary cycles by their unique lexicographically least
    # vertex, using an explicit stack rather than the producer's recursion.
    found = []
    for first in sorted(graph):
        stack = [(first, (first,))]
        while stack:
            vertex, path = stack.pop()
            for nxt in graph[vertex]:
                if nxt == first:
                    found.append(path)
                elif nxt > first and nxt not in path:
                    stack.append((nxt, path+(nxt,)))
    cycles = [tuple(tuple(map(int, word)) for word in c) for c in report["catalogue"]["simple_cycles"]]
    assert sorted(found) == sorted(cycles) and len(set(cycles)) == 1024
    templates = {}
    for ri, (row, path) in enumerate(zip(source["accepting_paths"], paths)):
        for i in range(len(path)-(row["center_parity"] == "even")):
            for ci, cycle in enumerate(cycles):
                if path[i] in cycle:
                    templates[path[:i+1], ci, path[i+1:], row["center_parity"]] = ri, i
    actual_inventory = {(r[0], r[1], r[2]) for r in audit["outcomes"]}
    assert actual_inventory == {(ri, i, key[1]) for key, (ri, i) in templates.items()}
    assert len(actual_inventory) == len(audit["outcomes"]) == 245322

    @lru_cache(None)
    def walk(state, domain, word):
        last = None
        for bits in word:
            key = state, domain, bits
            assert key in checked, key
            last = checked[key]
            if last is None:
                return None
            state, domain = last[:2]
        return state, domain, last[2] if last else None

    initial = {
        "01100110": ((0, 0, 1), (1, -1, 1)),
        "11100110": ((1, 0, 2), (1, -1, 1)),
        "10001110": ((1, 2, 4), (1, -2, 2)),
        "10011110": ((1, 2, 4), (1, 0, 2)),
    }
    norms = {r["id"]: r for r in report["norm_certificates"]}
    for row in norms.values():
        verify_norm(row)
    verify_recurrences(report, source)
    matrix = [[F(-3, 4), F(-1, 2)], [F(1, 2), F(-1)]]
    q = [[4, -1], [-1, 4]]
    assert matrix_multiply(matrix_multiply(list(zip(*matrix)), q), matrix) == q

    counts, cutoff_counts = Counter(), Counter()
    for ri, i, ci, status, cutoff, accepted, algebra_id in audit["outcomes"]:
        path, row = paths[ri], source["accepting_paths"][ri]
        base, parity = row["base_domain"]["minimum_base"], row["center_parity"]
        prefix, suffix = path[:i+1], path[i+1:]
        p, t = initial["".join(map(str, prefix[0]))]
        state, domain, _ = walk((p, t, prefix[0]), (2, 4, 2, None), prefix[1:])
        entry = state, domain
        cycle = cycles[ci]
        off = cycle.index(prefix[-1])
        rotated = cycle[off:]+cycle[:off]
        loop = rotated[1:]+rotated[:1]
        if status == "actual_state_loop":
            nxt = walk(state, domain, loop)
            assert nxt is not None and nxt[1][2] <= base
            assert nxt[1][3] is None or base <= nxt[1][3]
            assert (base-nxt[1][0]) % nxt[1][1] == 0
            assert integer_state(state, base) == integer_state(nxt[0], base)
            assert accepted == []
        else:
            observed = []
            last_n = cutoff-1 if status == "failed_prefix" else cutoff
            for n in range(last_n+1):
                ending = walk(state, domain, suffix)
                if ending is not None:
                    target, td, even = ending
                    ad = odd_accept(target, td) if parity == "odd" else even
                    if ad is not None:
                        assert ad[2] == ad[3]
                        observed.append([n, ad[2]])
                if n < last_n:
                    state, domain, _ = walk(state, domain, loop)
            assert observed == accepted == [[0, base]]
            if status == "failed_prefix":
                assert walk(state, domain, loop) is None
                cutoff_counts[cutoff] += 1
            else:
                certificate = norms[algebra_id]
                assert state_key(certificate["initial_state"]) == entry[0]
                assert saved_domain(certificate["initial_domain"]) == entry[1]
                assert certificate["suffix"] == ["".join(map(str, b)) for b in suffix]
                assert certificate["parity"] == parity
                if status == "norm_proves_only_zero_repetitions":
                    upper = certificate["necessary_maximum_base"]
                    residue, modulus, lower, hi = entry[1]
                    assert [b for b in range(2, upper+1) if b >= lower and
                            (hi is None or b <= hi) and (b-residue) % modulus == 0] == [2]
                    s, d = entry
                    for _ in range(certificate["first_repetition_excluding_base_two"]):
                        s, d, _ = walk(s, d, loop)
                    assert not (d[2] <= 2 and (d[3] is None or 2 <= d[3]) and (2-d[0]) % d[1] == 0)
                else:
                    assert status == "repetition_budget" and cutoff == 32
                    assert certificate["necessary_maximum_base"] is None
        counts[status] += 1
    assert dict(counts) == report["proved_and_unresolved_status_counts"]
    for base in (27026, 51326):
        row = source["accepting_paths"][report["new_base_shortest_paths"][str(base)]["source_row"]]
        integer_return(base, row["integer_witness"]["digits_most_first"])
    names = ["docs/width15-carry-pumping.md", "scripts/probe_width15_carry_pumping.py",
             "scripts/validate_width15_carry_pumping.py", "results/width15_carry_pumping.json",
             report["compact_audit"], "scripts/validate_base2906_carry_structure.py",
             "scripts/validate_core_carry_pumping.py", "results/parametric_core_layers_width15.json"]
    result = {"status": "passed", "source_sha256": {p: sha256((ROOT/p).read_bytes()).hexdigest() for p in names},
              "independent_symbolic_edges": len(checked), "successful_edge_domains": successes,
              "empty_edge_domains": failures, "simple_cycles_reenumerated": len(cycles),
              "templates_independently_replayed": len(audit["outcomes"]),
              "norm_certificates_checked": len(norms), "proved_and_unresolved_status_counts": dict(counts),
              "all_index_new_base_recurrence_reductions": 2,
              "first_failed_repetition_counts": dict(sorted(cutoff_counts.items())),
              "new_base_integer_return_controls": 2,
              "scope": "Every saved template and fixed-edge domain independently replayed. Unresolved means only the stated 32 repetitions were checked, not an exclusion beyond them."}
    (ROOT/"results/width15_carry_pumping_validation.json").write_text(json.dumps(result, indent=2)+"\n")
    print(json.dumps({k: result[k] for k in ("status", "independent_symbolic_edges", "templates_independently_replayed", "norm_certificates_checked")}))


if __name__ == "__main__":
    main()
