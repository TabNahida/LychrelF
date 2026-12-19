"""All-index single-loop certificates on the three new width-17 backbones.

Only the carry graph induced by saved base-52866/base-4073906 paths is
classified. A separate exact two-anchor recurrence is derived, without
claiming an all-index exclusion for simultaneous insertions.
"""

from collections import defaultdict
from fractions import Fraction as F
from hashlib import sha256
import json
from pathlib import Path

from parametric_core_bases import Affine
from probe_core_carry_pumping import bitword, simple_cycles
from probe_width15_carry_pumping import Linear, coordinate_edge, norm_certificate
from certify_carry_pumping_remainder import derive_conic

ROOT = Path(__file__).resolve().parents[1]
SOURCE = "results/terminal_core_layers_width17.json"
DENOMINATOR = 262144
CONTROL_INDEX = 128
JOINT_CONTROL = 8
ORBIT_CAP = 10000
T3 = [[0, 1, 0], [0, 0, 1], [64, 12, -3]]
T2 = [[0, 1], [-16, -7]]


def multiply(a, b):
    return [[sum(x*y for x, y in zip(row, col)) for col in zip(*b)] for row in a]


def identity(n):
    return [[int(i == j) for j in range(n)] for i in range(n)]


def power(a, n):
    out = identity(len(a))
    for _ in range(n):
        out = multiply(out, a)
    return out


def polynomial(matrix, coefficients):
    powers = [identity(len(matrix))]
    for _ in coefficients[1:]:
        powers.append(multiply(powers[-1], matrix))
    return [[sum(c*p[i][j] for c, p in zip(coefficients, powers))
             for j in range(len(matrix))] for i in range(len(matrix))]


def linear(raw):
    return Linear((0, 0, F(raw[0], raw[2]), F(raw[1], raw[2])))


def center_form(bits, suffix):
    p, t = Linear((1, 0, 0, 0)), Linear((0, 1, 0, 0))
    for nxt in suffix:
        p, t, high = coordinate_edge(p, t, bits, nxt)
        bits = nxt
    return p-high


def terms(row, depth, count):
    path = [tuple(s["carries"]) for s in row["symbolic_state_path"]]
    raw = row["symbolic_state_path"][depth]
    p, t = linear(raw["low_digit"]), linear(raw["high_image_digit"])
    functional = center_form(path[depth], path[depth+1:])
    pairs = []
    for n in range(count):
        residual = p*functional[0]+t*functional[1]+Linear((0, 0, *functional[2:]))
        pair = [v*DENOMINATOR*4**n for v in residual[2:]]
        assert all(v.denominator == 1 for v in pair)
        pairs.append(list(map(int, pair)))
        p, t, _ = coordinate_edge(p, t, path[depth], path[depth])
    return pairs, list(map(str, functional))


def orbit(matrix, initial, modulus, targets=()):
    start = tuple(v % modulus for v in initial)
    current, states = start, []
    for _ in range(ORBIT_CAP):
        states.append(list(current))
        current = tuple(sum(a*b for a, b in zip(row, current)) % modulus for row in matrix)
        if current == start:
            break
    else:
        raise AssertionError("modular orbit budget reached")
    assert len(set(map(tuple, states))) == len(states)
    return {"modulus": modulus, "states": states, "period": len(states),
            "closing_state": list(current),
            "target_index_residues": {str(t): [n for n, s in enumerate(states) if s[0] == t % modulus]
                                      for t in targets}}


def lift(matrix, exponent, prime, initial):
    raised = power(matrix, exponent)
    b = [[(raised[i][j]-int(i == j))//prime for j in range(len(matrix))]
         for i in range(len(matrix))]
    assert raised == [[int(i == j)+prime*b[i][j] for j in range(len(matrix))]
                      for i in range(len(matrix))]
    derivative = sum(x*y for x, y in zip(b[0], initial))
    assert derivative % prime
    return {"prime": prime, "exponent": exponent, "matrix_power": raised,
            "B": b, "projected_derivative": derivative,
            "projected_derivative_residue": derivative % prime}


def valuation(value, prime):
    assert value
    out = 0
    while value % prime == 0:
        value //= prime
        out += 1
    return out


def generate(initial, recurrence, count):
    values = [row[:] for row in initial]
    while len(values) < count:
        values.append([sum(c*values[-1-j][i] for j, c in enumerate(recurrence)) for i in (0, 1)])
    return values


def joint(row):
    path = [tuple(s["carries"]) for s in row["symbolic_state_path"]]
    raw = row["symbolic_state_path"][2]
    p0, t0 = linear(raw["low_digit"]), linear(raw["high_image_digit"])
    grid = []
    for n in range(JOINT_CONTROL+1):
        p, t, bits = p0, t0, path[2]
        for nxt in path[3:8]:
            p, t, _ = coordinate_edge(p, t, bits, nxt)
            bits = nxt
        line = []
        for m in range(JOINT_CONTROL+1):
            pp, tt, high = coordinate_edge(p, t, bits, bits)
            coefficients = [(pp-high)[i]*DENOMINATOR*4**(n+m) for i in (2, 3)]
            assert all(x.denominator == 1 for x in coefficients)
            line.append(list(map(int, coefficients)))
            p, t = pp, tt
        grid.append(line)
        p0, t0, _ = coordinate_edge(p0, t0, path[2], path[2])
    for n in range(len(grid)):
        for m in range(len(grid[n])):
            for i in (0, 1):
                if n >= 3:
                    assert grid[n][m][i] == -3*grid[n-1][m][i]+12*grid[n-2][m][i]+64*grid[n-3][m][i]
                if m >= 2:
                    assert grid[n][m][i] == -7*grid[n][m-1][i]-16*grid[n][m-2][i]
    integer = [[n, m, -d//c] for n, line in enumerate(grid) for m, (c, d) in enumerate(line) if c and d % c == 0]
    assert integer == [[0, 0, 52866]]
    residue_pairs = [[1, 0], [0, 1], [2, 2]]
    assert all([v % 3 for v in pair] == residue_pairs[n % 3]
               for n, line in enumerate(grid) for pair in line)
    return {"n": "extra early 00001100 loops at depth 2",
            "m": "extra terminal 11110000 loops at depth 7",
            "center_denominator": "262144 * 4**(n+m)",
            "n_recurrence_newest_first": [-3, 12, 64],
            "m_recurrence_newest_first": [-7, -16],
            "seed_rectangle_n_0_to_2_m_0_to_1": [line[:2] for line in grid[:3]],
            "centered_u_coefficients_b_one": [["7/960", "-71/480"], ["-61/480", "-67/240"]],
            "bridge_shift_g_coefficients_b_one": [["-83/768", "-853/768"], ["65/384", "-137/384"]],
            "all_index_identity": "R(n,m) = ell*M**(n+m+5)*u + ell*M**m*g",
            "ell": ["-7/4", "-1/2"],
            "all_index_mod3_obstruction": {
                "coefficient_pair_by_n_residue_independent_of_m": residue_pairs,
                "excluded_n_residue": 1,
                "necessary_base_residue_by_n_residue": {"0": 0, "1": None, "2": 2},
                "scope": "Every m >= 0; the n = 1 mod 3 strip has no integer center in any base."},
            "finite_control_maximum_each_index": JOINT_CONTROL,
            "finite_control_grid": grid, "finite_control_integer_centers": integer,
            "all_positive_joint_insertions_excluded": False}


def main():
    source = json.loads((ROOT/SOURCE).read_text())
    for name, expected in source["sources_sha256"].items():
        assert sha256((ROOT/name).read_bytes()).hexdigest() == expected, name
    selected = [(i, r) for i, r in enumerate(source["accepting_paths"])
                if r["integer_witness"]["base"] in (52866, 4073906)]
    assert [i for i, _ in selected] == [241, 268, 276]
    graph, paths = defaultdict(set), {}
    for i, row in selected:
        paths[i] = tuple(tuple(s["carries"]) for s in row["symbolic_state_path"])
        for a, b in zip(paths[i], paths[i][1:]):
            graph[a].add(b)
            graph[b]
    cycles = simple_cycles(graph)
    assert bitword([c[0] for c in cycles]) == ["00001100", "11110000"]
    assert all(len(c) == 1 for c in cycles)
    templates = []
    for i, row in selected:
        for depth in range(len(paths[i])-(row["center_parity"] == "even")):
            for cycle in cycles:
                if paths[i][depth] in cycle:
                    templates.append({"source_row": i, "insertion_depth": depth,
                                      "cycle": bitword(cycle), "suffix": bitword(paths[i][depth+1:]),
                                      "parity": row["center_parity"]})
    assert [(r["source_row"], r["insertion_depth"]) for r in templates] == [(268, 1), (268, 2), (268, 7)]
    row = source["accepting_paths"][268]
    early, early_form = terms(row, 1, 16)
    duplicate, _ = terms(row, 2, 16)
    terminal, terminal_form = terms(row, 7, 16)
    assert early == duplicate
    assert early[:3] == [[-11, 581526], [85629, 1855366], [1044293, 11085302]]
    assert terminal[:2] == [[-11, 581526], [99709, -2121594]]
    assert early == generate(early[:3], [-3, 12, 64], 16)
    assert terminal == generate(terminal[:2], [-7, -16], 16)
    raw = row["symbolic_state_path"][1]
    s = (Affine(*raw["low_digit"]), Affine(*raw["high_image_digit"]), *raw["carries"])
    norm = norm_certificate(s, paths[268][2:], "even")
    norm["initial_state"] = raw
    conic = derive_conic(norm, DENOMINATOR)
    assert conic["conic_coefficients"] == [38, -29, 8, 14050560, -8106240, 2008578457600]
    targets_early = [-715, -11, 5, 13]
    iv = pow(4, -1, 8573)
    normalized = [[0, 1, 0], [0, 0, 1], [1, 3*iv % 8573, -3*iv % 8573]]
    normalized_initial = [p[0]*pow(iv, n, 8573) % 8573 for n, p in enumerate(early[:3])]
    no_8573 = orbit(normalized, normalized_initial, 8573, [0])
    assert no_8573["period"] == 2143 and not no_8573["target_index_residues"]["0"]
    early17 = orbit(T3, [p[0] for p in early[:3]], 17, targets_early)
    assert all(not early17["target_index_residues"][str(t)] for t in (-715, 5, 13))
    early3 = orbit(T3, [p[0] for p in early[:3]], 3, [-11])
    assert early3["target_index_residues"]["-11"] == [0]
    early_lift = lift(T3, 3, 3, [p[0] for p in early[:3]])
    assert early_lift["projected_derivative"] == -702008
    c, d = terminal[0]
    cn, dn = terminal[1]
    wronskian, q = c*dn-cn*d, cn*cn+7*c*cn+16*c*c
    assert wronskian == -2**20*3*5**2*11*67
    assert q == 2**21*3*1579 and q % 67 == 32 and pow(32, 33, 67) == 66
    terminal17 = orbit(T2, [p[0] for p in terminal[:2]], 17, [-275, -11, 5])
    assert not terminal17["target_index_residues"]["-275"]
    assert terminal17["target_index_residues"]["-11"] == [0]
    terminal3 = orbit(T2, [p[0] for p in terminal[:2]], 3, [5])
    assert terminal3["period"] == 1 and not terminal3["target_index_residues"]["5"]
    terminal_lift = lift(T2, 8, 17, [p[0] for p in terminal[:2]])
    assert terminal_lift["projected_derivative_residue"] == 3
    controls = {}
    for name, initial, recurrence in (("early", early[:3], [-3, 12, 64]),
                                      ("terminal", terminal[:2], [-7, -16])):
        values = generate(initial, recurrence, CONTROL_INDEX+1)
        assert all(c % 8 == 5 for c, d in values)
        assert [n for n, (c, d) in enumerate(values) if d % c == 0] == [0]
        valuations = []
        for n, (c, d) in enumerate(values):
            if name == "early" and n:
                assert valuation(c+11, 3) == valuation(n, 3)
                valuations.append([n, valuation(c+11, 3)])
            if name == "terminal" and n and n % 8 == 0:
                assert valuation(c+11, 17) == 1+valuation(n//8, 17)
                valuations.append([n, valuation(c+11, 17)])
        controls[name] = {"maximum_index": CONTROL_INDEX, "integer_center_indices": [0],
                          "valuation_checks": valuations}
    matrices = {"A": [[-3, -2, 2, -2], [2, -4, 4, -4], [0, 0, 4, 0], [0, 0, 0, 4]],
                "B": [[-3, -2, 6, -6], [2, -4, 0, 0], [0, 0, 4, 0], [0, 0, 0, 4]]}
    assert polynomial(matrices["A"], [-64, -12, 3, 1]) == [[0]*4 for _ in range(4)]
    assert multiply([list(map(F, terminal_form))], polynomial(matrices["B"], [16, 7, 1])) == [[0]*4]
    result = {"schema": 1, "status": "three_new_backbone_single_loop_templates_resolved_for_all_indices",
              "source_rows": [{"row": i, "base": r["integer_witness"]["base"], "width": r["width"],
                               "parity": r["center_parity"], "path": bitword(paths[i])} for i, r in selected],
              "induced_graph": {"vertices": bitword(sorted(graph)),
                                "edges": [bitword([s, t]) for s in sorted(graph) for t in sorted(graph[s])],
                                "simple_cycles": [bitword(c) for c in cycles]},
              "templates": templates, "denominator_before_repetition_scaling": DENOMINATOR,
              "four_times_affine_coordinate_maps": matrices,
              "early_loop": {"initial_pairs": early[:3], "recurrence": [-3, 12, 64],
                             "suffix_functional_p_t_b_one": early_form, "norm": norm, "conic": conic,
                             "constant_factorization": {"2": 16, "5": 2, "11": 1, "13": 1, "8573": 1},
                             "necessary_targets": targets_early, "normalized_mod8573_orbit": no_8573,
                             "mod17_orbit": early17, "mod3_orbit": early3, "transfer": T3,
                             "lifting": early_lift, "all_positive_n_identity": "v_3(C_n+11)=v_3(n)"},
              "terminal_loop": {"initial_pairs": terminal[:2], "recurrence": [-7, -16],
                                "suffix_functional_p_t_b_one": terminal_form,
                                "wronskian_at_zero": wronskian, "quadratic_norm_at_zero": q,
                                "mod67_nonresidue": {"Q_residue": 32, "exponent": 33, "power": 66},
                                "necessary_targets": [-275, -11, 5], "mod17_orbit": terminal17,
                                "mod3_orbit": terminal3, "transfer": T2, "lifting": terminal_lift,
                                "all_positive_k_identity": "v_17(C_(8*k)+11)=1+v_17(k)"},
              "finite_controls": controls, "two_anchor_reduction": joint(row),
              "budgets": {"reconnaissance_simple_cycle_cap": 10000, "reconnaissance_template_cap": 20000,
                          "per_experiment_seconds": 60, "modular_orbit_transition_cap": ORBIT_CAP,
                          "discovery_moduli": [3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47,
                                               53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 8573],
                          "core_trajectory_or_base_search": False},
              "scope": "All nonnegative repetition counts for one simple cycle at one eligible anchor in the graph induced by the three saved new-base paths. No positive insertion accepts; zero accepts in base 52866. Joint insertions have an exact recurrence and an all-m exclusion for n = 1 mod 3. The remaining joint strips have only a finite 9 by 9 control, not an all-index exclusion. No global carry-graph or ordinary Lychrel classification."}
    names = [SOURCE, "docs/new_core_excursions.md", "scripts/new_core_excursions.py",
             "scripts/new_core_excursions_validate.py", "scripts/parametric_core_bases.py",
             "scripts/probe_core_carry_pumping.py", "scripts/probe_width15_carry_pumping.py",
             "scripts/certify_carry_pumping_remainder.py", "docs/terminal-core-centers.md"]
    result["source_sha256"] = {name: sha256((ROOT/name).read_bytes()).hexdigest() for name in names}
    output = ROOT/"results/new_core_excursions.json"
    output.write_text(json.dumps(result, indent=2)+"\n")
    print(json.dumps({"status": result["status"], "templates": len(templates), "output": str(output)}))


if __name__ == "__main__":
    main()
