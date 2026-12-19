"""Independent Fraction, graph, conic, and modular audit of new excursions.

No producer, production symbolic coordinate class, conic helper, or
production domain implementation is imported.
"""

from collections import defaultdict, deque
from fractions import Fraction as F
from hashlib import sha256
from itertools import product
import json
from math import gcd, lcm, isqrt
from pathlib import Path

from validate_base2906_carry_structure import (
    affine, edge, integer_return, restrict,
)

ROOT = Path(__file__).resolve().parents[1]
INPUT = "results/new_core_excursions.json"


def plus(*vectors):
    return tuple(sum(values) for values in zip(*vectors))


def times(scalar, vector):
    return tuple(scalar*v for v in vector)


def free_edge(p, t, old, new):
    """Original eight digit equations, with four free coordinates."""
    cl, cr, dl, dr, el, er, hl, hr = old
    cnl, cnr, dnl, dnr, enl, enr, hnl, hnr = new
    base, one = (F(0), F(0), F(1), F(0)), (F(0), F(0), F(0), F(1))
    sy = plus(p, times(hnl, base), times(-hl, one))
    high = plus(sy, times(-hr, base), times(hnr, one))
    low = times(F(1, 4), plus(sy, times(-4, high), times(-2, t),
        times(2*(cnl+cr+dnl)+enl+er, base), times(-2*(cl+cnr+dl)-el-enr, one)))
    zl = plus(low, high, times(cl, one), times(-cnl, base))
    zr = plus(low, high, times(cnr, one), times(-cr, base))
    fl = plus(zl, zr, times(dl, one), times(-dnl, base))
    fr = plus(zl, zr, times(dnr, one), times(-dr, base))
    yl = plus(fl, t, times(el, one), times(-enl, base))
    yr = plus(fl, t, times(enr, one), times(-er, base))
    assert plus(yl, yr, times(hl, one), times(-hnl, base)) == p
    assert plus(yl, yr, times(hnr, one), times(-hr, base)) == high
    return low, fr, high


def multiply(left, right):
    rows, inner, columns = len(left), len(right), len(right[0])
    assert all(len(row) == inner for row in left)
    return [[sum(left[i][k]*right[k][j] for k in range(inner))
             for j in range(columns)] for i in range(rows)]


def eye(n):
    return [[int(i == j) for j in range(n)] for i in range(n)]


def matrix_power(matrix, exponent):
    result = eye(len(matrix))
    while exponent:
        if exponent & 1:
            result = multiply(result, matrix)
        matrix = multiply(matrix, matrix)
        exponent //= 2
    return result


def transpose(matrix):
    return list(map(list, zip(*matrix)))


def matrix_polynomial(matrix, coefficients):
    result, power = [[0]*len(matrix) for _ in matrix], eye(len(matrix))
    for coefficient in coefficients:
        result = [[a+coefficient*b for a, b in zip(row, prow)] for row, prow in zip(result, power)]
        power = multiply(power, matrix)
    return result


def inverse2(matrix):
    (a, b), (c, d) = matrix
    det = a*d-b*c
    assert det
    return [[d/det, -b/det], [-c/det, a/det]]


def verify_orbit(matrix, initial, saved):
    modulus, states = saved["modulus"], saved["states"]
    assert states[0] == [x % modulus for x in initial]
    assert saved["period"] == len(states) == len(set(map(tuple, states)))
    for before, after in zip(states, states[1:]+states[:1]):
        expected = [sum(a*b for a, b in zip(row, before)) % modulus for row in matrix]
        assert after == expected
    assert saved["closing_state"] == states[0]
    for target, indices in saved["target_index_residues"].items():
        assert indices == [i for i, row in enumerate(states) if row[0] == int(target) % modulus]
    return len(states)


def verify_lift(matrix, initial, saved):
    size, prime, exponent = len(matrix), saved["prime"], saved["exponent"]
    assert prime > 2 and all(prime % d for d in range(2, isqrt(prime)+1))
    raised = matrix_power(matrix, exponent)
    assert raised == saved["matrix_power"]
    assert raised == [[int(i == j)+prime*saved["B"][i][j] for j in range(size)] for i in range(size)]
    derivative = sum(a*b for a, b in zip(saved["B"][0], initial))
    assert derivative == saved["projected_derivative"]
    assert derivative % prime == saved["projected_derivative_residue"] != 0


def source_pair(raw):
    return (F(0), F(0), *affine(raw))


def suffix_functional(bits, suffix):
    p, t = (F(1), F(0), F(0), F(0)), (F(0), F(1), F(0), F(0))
    for new in suffix:
        p, t, high = free_edge(p, t, bits, new)
        bits = new
    return plus(p, times(-1, high))


def coefficient_pairs(raw, bits, suffix, count):
    p, t = source_pair(raw["low_digit"]), source_pair(raw["high_image_digit"])
    rows = []
    for n in range(count):
        x, y, old = p, t, bits
        for new in suffix:
            x, y, high = free_edge(x, y, old, new)
            old = new
        coefficients = [v*262144*4**n for v in plus(x, times(-1, high))[2:]]
        assert all(v.denominator == 1 for v in coefficients)
        rows.append(list(map(int, coefficients)))
        p, t, _ = free_edge(p, t, bits, bits)
    return rows


def derive_conic(raw, functional, fixed):
    coefficients = [[x-y for x, y in zip(affine(raw[field]), f)]
                    for field, f in zip(("low_digit", "high_image_digit"), fixed)]
    inverse = inverse2(coefficients)
    offset = [sum(functional[k]*fixed[k][j] for k in (0, 1))+functional[j+2] for j in (0, 1)]
    row = functional[:2]
    dual_norm = (4*row[0]**2+2*row[0]*row[1]+4*row[1]**2)/15
    forms = [[inverse[0][i], inverse[1][i],
              -262144*sum(offset[k]*inverse[k][i] for k in (0, 1))] for i in (0, 1)]
    # A homogeneous quadratic dictionary avoids the producer's conic helper.
    polynomial = defaultdict(F)
    for left, right, scalar in ((forms[0], forms[0], 4), (forms[0], forms[1], 2), (forms[1], forms[1], 4)):
        for i in range(3):
            for j in range(3):
                polynomial[tuple(sorted((i, j)))] += scalar*left[i]*right[j]
    polynomial[2, 2] -= 15*262144**2*dual_norm
    values = [polynomial[p] for p in ((0, 0), (0, 1), (1, 1), (0, 2), (1, 2), (2, 2))]
    denominator = lcm(*(v.denominator for v in values))
    integers = [int(v*denominator) for v in values]
    common = gcd(*integers)
    return [v//common for v in integers], coefficients, inverse, offset, dual_norm


def valuation(value, prime):
    assert value
    index = 0
    while value % prime == 0:
        value //= prime
        index += 1
    return index


def main():
    data = json.loads((ROOT/INPUT).read_text())
    bindings = data["source_sha256"]
    for name, expected in bindings.items():
        assert sha256((ROOT/name).read_bytes()).hexdigest() == expected, name
    source = json.loads((ROOT/"results/terminal_core_layers_width17.json").read_text())
    graph, paths = defaultdict(set), {}
    initial = {
        "11100110": ((F(1, 2), F(0)), (F(1), F(-1))),
        "10001110": ((F(1, 4), F(1, 2)), (F(1, 2), F(-1))),
    }
    prefix_edges = 0
    for saved in data["source_rows"]:
        row = source["accepting_paths"][saved["row"]]
        assert (row["integer_witness"]["base"], row["width"], row["center_parity"]) == (saved["base"], saved["width"], saved["parity"])
        words = ["".join(map(str, s["carries"])) for s in row["symbolic_state_path"]]
        assert words == saved["path"]
        paths[saved["row"]] = [tuple(map(int, s)) for s in words]
        p, t = initial[words[0]]
        domain = (2, 4, 2, None)
        for i, raw in enumerate(row["symbolic_state_path"]):
            assert (affine(raw["low_digit"]), affine(raw["high_image_digit"])) == (p, t)
            if i+1 < len(words):
                a, b = paths[saved["row"]][i:i+2]
                digits = edge(p, t, a, b)
                domain = restrict(domain, list(digits.values()))
                assert domain is not None
                p, t = digits["low_core_digit"], digits["f_high"]
                graph[words[i]].add(words[i+1])
                graph[words[i+1]]
                prefix_edges += 1
        integer_return(saved["base"], row["integer_witness"]["digits_most_first"])
    assert sorted(graph) == data["induced_graph"]["vertices"]
    assert [[s, t] for s in sorted(graph) for t in sorted(graph[s])] == data["induced_graph"]["edges"]
    loops = [s for s in sorted(graph) if s in graph[s]]
    assert [[s] for s in loops] == data["induced_graph"]["simple_cycles"]
    indegree = {s: 0 for s in graph}
    for s in graph:
        for t in graph[s]-{s}:
            indegree[t] += 1
    queue, topological = deque(s for s in graph if not indegree[s]), []
    while queue:
        s = queue.popleft()
        topological.append(s)
        for t in graph[s]-{s}:
            indegree[t] -= 1
            if not indegree[t]:
                queue.append(t)
    assert len(topological) == len(graph) == 23
    templates = []
    for saved in data["source_rows"]:
        words = saved["path"]
        for d, word in enumerate(words[:len(words)-(saved["parity"] == "even")]):
            if word in loops:
                templates.append({"source_row": saved["row"], "insertion_depth": d, "cycle": [word],
                                  "suffix": words[d+1:], "parity": saved["parity"]})
    assert templates == data["templates"] and len(templates) == 3
    row, path = source["accepting_paths"][268], paths[268]
    pfree, tfree = (F(1), F(0), F(0), F(0)), (F(0), F(1), F(0), F(0))
    matrices = {}
    for name, depth in (("A", 1), ("B", 7)):
        p, t, _ = free_edge(pfree, tfree, path[depth], path[depth])
        matrix = [[int(4*v) for v in r] for r in (p, t)]+[[0, 0, 4, 0], [0, 0, 0, 4]]
        assert matrix == data["four_times_affine_coordinate_maps"][name]
        matrices[name] = matrix
    m = [[F(v, 4) for v in r[:2]] for r in matrices["A"][:2]]
    q = [[4, -1], [-1, 4]]
    assert multiply(transpose(m), multiply(q, m)) == q
    assert matrix_polynomial(matrices["A"], [-64, -12, 3, 1]) == [[0]*4 for _ in range(4)]
    early, terminal = data["early_loop"], data["terminal_loop"]
    forms = {}
    for label, depth, group in (("early", 1, early), ("terminal", 7, terminal)):
        form = suffix_functional(path[depth], path[depth+1:])
        assert list(map(str, form)) == group["suffix_functional_p_t_b_one"]
        forms[label] = form
        pairs = coefficient_pairs(row["symbolic_state_path"][depth], path[depth], path[depth+1:], 16)
        assert pairs[:len(group["initial_pairs"])] == group["initial_pairs"]
        recurrence = group["recurrence"]
        for n in range(len(recurrence), len(pairs)):
            assert pairs[n] == [sum(c*pairs[n-1-i][j] for i, c in enumerate(recurrence)) for j in (0, 1)]
        if label == "early":
            assert pairs == coefficient_pairs(row["symbolic_state_path"][2], path[2], path[3:], 16)
    assert multiply([forms["terminal"]], matrix_polynomial(matrices["B"], [16, 7, 1])) == [[0]*4]
    fixed_a = [[F(2, 15), -F(2, 15)], [F(8, 15), -F(8, 15)]]
    fixed_b = [[F(4, 5), -F(4, 5)], [F(1, 5), -F(1, 5)]]
    for fixed, depth in ((fixed_a, 1), (fixed_b, 7)):
        vectors = [(F(0), F(0), *r) for r in fixed]
        assert free_edge(*vectors, path[depth], path[depth])[:2] == tuple(vectors)
    conic, coefficients, inverse, offset, norm = derive_conic(row["symbolic_state_path"][1], forms["early"], fixed_a)
    assert conic == early["conic"]["conic_coefficients"]
    assert [[str(v) for v in r] for r in coefficients] == early["conic"]["initial_centered_coefficient_matrix"]
    assert [[str(v) for v in r] for r in inverse] == early["conic"]["inverse_coefficient_matrix"]
    assert norm == 1 and list(map(str, offset)) == early["norm"]["centered_offset_coefficients_b_one"]
    assert conic[-1] == 2**16*5**2*11*13*8573
    assert conic[3] % 5 == conic[4] % 5 == 0 and valuation(conic[-1], 5) == 2
    assert all(8573 % i for i in range(2, isqrt(8573)+1))
    divs = [5**a*11**b*13**c for a, b, c in product(range(2), repeat=3)]
    assert sorted(x for d in divs for x in (-d, d) if x % 8 == 5) == early["necessary_targets"]
    iv = pow(4, -1, 8573)
    normalized = [[0, 1, 0], [0, 0, 1], [1, 3*iv % 8573, -3*iv % 8573]]
    orbit_checks = verify_orbit(normalized, [p[0]*pow(iv, n, 8573) for n, p in enumerate(early["initial_pairs"])], early["normalized_mod8573_orbit"])
    assert not early["normalized_mod8573_orbit"]["target_index_residues"]["0"]
    for group in (early, terminal):
        recurrence = group["recurrence"]
        size = len(recurrence)
        transfer = [[int(j == i+1) for j in range(size)] for i in range(size-1)]+[list(reversed(recurrence))]
        assert transfer == group["transfer"]
        initial_c = [p[0] for p in group["initial_pairs"]]
        for key in ("mod3_orbit", "mod17_orbit"):
            orbit_checks += verify_orbit(transfer, initial_c, group[key])
        verify_lift(transfer, initial_c, group["lifting"])
    assert all(not early["mod17_orbit"]["target_index_residues"][str(t)] for t in (-715, 5, 13))
    assert early["mod3_orbit"]["target_index_residues"]["-11"] == [0]
    (c, d), (cn, dn) = terminal["initial_pairs"]
    w, norm = c*dn-cn*d, cn*cn+7*c*cn+16*c*c
    assert w == terminal["wronskian_at_zero"] == -2**20*3*25*11*67
    assert norm == terminal["quadratic_norm_at_zero"] == 2**21*3*1579
    transfer2 = terminal["transfer"]
    assert transfer2[0][0]*transfer2[1][1]-transfer2[0][1]*transfer2[1][0] == 16
    quadratic = [[F(16), F(7, 2)], [F(7, 2), F(1)]]
    assert multiply(transpose(transfer2), multiply(quadratic, transfer2)) == [
        [16*v for v in r] for r in quadratic]
    assert norm % 67 == 32 and pow(32, 33, 67) == 66
    assert all(67 % i for i in range(2, isqrt(67)+1))
    terminal_divs = [5**a*11**b for a in range(3) for b in range(2)]
    assert sorted(x for d in terminal_divs for x in (-d, d) if x % 8 == 5) == terminal["necessary_targets"]
    assert terminal["mod3_orbit"]["states"] == [[1, 1]]
    assert terminal["mod17_orbit"]["target_index_residues"]["-11"] == [0]
    assert not terminal["mod17_orbit"]["target_index_residues"]["-275"]
    finite_terms = 0
    for name, group in (("early", early), ("terminal", terminal)):
        saved = data["finite_controls"][name]
        pairs = [r[:] for r in group["initial_pairs"]]
        while len(pairs) <= saved["maximum_index"]:
            pairs.append([sum(c*pairs[-1-i][j] for i, c in enumerate(group["recurrence"])) for j in (0, 1)])
        assert [n for n, (c, d) in enumerate(pairs) if d % c == 0] == saved["integer_center_indices"] == [0]
        values = []
        for n, (c, d) in enumerate(pairs):
            assert c % 8 == 5
            if name == "early":
                e = 4**n
                assert sum(a*b for a, b in zip(conic, (c*c, c*d, d*d, c*e, d*e, e*e))) == 0
                if n:
                    assert valuation(c+11, 3) == valuation(n, 3)
                    values.append([n, valuation(c+11, 3)])
            else:
                if n+1 < len(pairs):
                    cn, dn = pairs[n+1]
                    assert c*dn-cn*d == w*16**n
                    assert cn*cn+7*c*cn+16*c*c == norm*16**n
                if n and n % 8 == 0:
                    assert valuation(c+11, 17) == 1+valuation(n//8, 17)
                    values.append([n, valuation(c+11, 17)])
        assert values == saved["valuation_checks"]
        finite_terms += len(pairs)
    joint = data["two_anchor_reduction"]
    raw = row["symbolic_state_path"][2]
    p0, t0 = source_pair(raw["low_digit"]), source_pair(raw["high_image_digit"])
    fa = [(F(0), F(0), *r) for r in fixed_a]
    fb = [(F(0), F(0), *r) for r in fixed_b]
    u = [plus(v, times(-1, f))[2:] for v, f in zip((p0, t0), fa)]
    p, t, bits = *fa, path[2]
    for new in path[3:8]:
        p, t, _ = free_edge(p, t, bits, new)
        bits = new
    g = [plus(v, times(-1, f))[2:] for v, f in zip((p, t), fb)]
    assert [list(map(str, r)) for r in u] == joint["centered_u_coefficients_b_one"]
    assert [list(map(str, r)) for r in g] == joint["bridge_shift_g_coefficients_b_one"]
    ell = [list(map(F, joint["ell"]))]
    for n, line in enumerate(joint["finite_control_grid"]):
        for j, expected in enumerate(line):
            part1 = multiply(multiply(ell, matrix_power(m, n+j+5)), u)[0]
            part2 = multiply(multiply(ell, matrix_power(m, j)), g)[0]
            coefficients = [(a+b)*262144*4**(n+j) for a, b in zip(part1, part2)]
            assert coefficients == expected
            for i in (0, 1):
                if n >= 3:
                    assert expected[i] == sum(c*joint["finite_control_grid"][n-1-k][j][i]
                                               for k, c in enumerate([-3, 12, 64]))
                if j >= 2:
                    assert expected[i] == -7*line[j-1][i]-16*line[j-2][i]
    integer_centers = [[n, m, -d//c] for n, line in enumerate(joint["finite_control_grid"])
                      for m, (c, d) in enumerate(line) if c and d % c == 0]
    assert integer_centers == joint["finite_control_integer_centers"] == [[0, 0, 52866]]
    obstruction = joint["all_index_mod3_obstruction"]
    residues = [[1, 0], [0, 1], [2, 2]]
    seeds = joint["seed_rectangle_n_0_to_2_m_0_to_1"]
    assert obstruction["coefficient_pair_by_n_residue_independent_of_m"] == residues
    assert all([v % 3 for v in pair] == residues[n] for n, line in enumerate(seeds) for pair in line)
    assert [v % 3 for v in joint["n_recurrence_newest_first"]] == [0, 0, 1]
    assert sum(joint["m_recurrence_newest_first"]) % 3 == 1
    necessary = {str(n): [b for b in range(3) if (c*b+d) % 3 == 0] for n, (c, d) in enumerate(residues)}
    assert necessary == {"0": [0], "1": [], "2": [2]}
    assert obstruction["necessary_base_residue_by_n_residue"] == {"0": 0, "1": None, "2": 2}
    assert not joint["all_positive_joint_insertions_excluded"]
    result = {"status": "independent_new_core_excursions_validation_passed",
              "source_integer_cores": 3, "reconstructed_prefix_edges": prefix_edges,
              "acyclic_remainder_topological_order": topological,
              "single_loop_templates_with_all_index_certificates": 3,
              "independent_modular_orbit_states": orbit_checks,
              "exact_lifting_identities": 2, "finite_one_parameter_terms": finite_terms,
              "independent_two_anchor_identity_controls": 81,
              "joint_all_m_excluded_n_residue_mod3": 1,
              "scope": "All-index single-loop conclusions follow from the documented target reductions and lifting lemma. The joint recurrence and n = 1 mod 3 exclusion are exact. Its 81 controls are not an exclusion of the remaining infinite joint strips.",
              "source_sha256": {name: sha256((ROOT/name).read_bytes()).hexdigest()
                                for name in sorted(set(bindings)|{INPUT, "scripts/validate_base2906_carry_structure.py"})}}
    output = ROOT/"results/new_core_excursions_validation.json"
    output.write_text(json.dumps(result, indent=2)+"\n")
    print(json.dumps({k: v for k, v in result.items() if k not in ("source_sha256", "acyclic_remainder_topological_order")}))


if __name__ == "__main__":
    main()
