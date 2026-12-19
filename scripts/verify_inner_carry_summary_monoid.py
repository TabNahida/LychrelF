"""Exact finite algebra behind the odd-base inner two-addition summary.

The nine symbolic wrapper actions are derived for all odd bases in the note.
This checker audits their closed table sets, twenty transformation normal
forms, six-element observation quotient, and independent integer controls.
"""

from hashlib import sha256
from itertools import product
from pathlib import Path
import json


ROOT = Path(__file__).resolve().parents[1]
REPORT = ROOT / "results/inner_carry_summary_monoid.json"


def bits(word):
    return tuple(map(int, word))


def label(table):
    return "".join(map(str, table))


EMPTY = bits("001101")
EVEN = tuple(map(bits, (
    "000000", "000011", "001011", "011000", "011011", "011100",
    "100100", "100101", "100111", "111100", "111111")))
ODD3 = tuple(map(bits, (
    "000000", "000001", "000011", "011000", "011001", "011011",
    "011100", "100100", "100111", "101100", "101111", "111100", "111111")))
ALL3 = tuple(sorted(set(EVEN) | set(ODD3) | {EMPTY}))
ALL1 = tuple(sorted(set(EVEN) | {EMPTY}))
NAMES = ("Z", "L-", "L+", "L1", "N", "H0", "H-", "H+", "H1")


def pack(e0, p0, e1, p1):
    return (e0, *p0, e1, *p1)


def abstract_action(name, table):
    e0, e1 = table[0], table[3]
    p0, p1 = table[1:3], table[4:6]
    if name == "Z":
        return bits("000000")
    if name == "L1":
        return bits("011011")
    if name == "H0":
        return bits("100100")
    if name == "H1":
        return bits("111111")
    if name == "L-":
        return bits("000000") if not e0 else pack(0, (0, 0), 0, p0)
    if name == "L+":
        return pack(0, p0, 0, (1, 1)) if not e0 else bits("011011")
    if name == "H-":
        return bits("100100") if not e1 else pack(1, (0, 0), 1, p1)
    if name == "H+":
        return pack(1, p1, 1, (1, 1)) if not e1 else bits("111111")
    assert name == "N"
    return pack(e0, p0 if e0 else (1, 1), e1, (0, 0) if e1 else p1)


def wrap_formula(table, A, base):
    out = []
    for alpha in (0, 1):
        gamma, low = divmod(A+alpha, base)
        epsilon = table[3*gamma]
        first_out, high = divmod(A+epsilon, base)
        out.append(first_out)
        U = low+high
        for beta in (0, 1):
            delta = (U+beta)//base
            eta = table[3*gamma+1+delta]
            out.append((U+eta)//base)
    return tuple(out)


def action_name(A, base):
    m = base//2
    if A <= m-2:
        return "Z"
    if A == m-1:
        return "L-"
    if A == m:
        return "L+"
    if A <= 2*m-1:
        return "L1"
    if A == 2*m:
        return "N"
    if A <= 3*m-1:
        return "H0"
    if A == 3*m:
        return "H-"
    if A == 3*m+1:
        return "H+"
    return "H1"


def apply_word(word, table):
    # Normal forms list the outermost wrapper first.
    for name in reversed(word):
        table = abstract_action(name, table)
    return table


NORMALS = (
    (), ("Z",), ("L-",), ("L+",), ("L1",), ("N",), ("H0",),
    ("H-",), ("H+",), ("H1",), ("L+", "Z"), ("N", "Z"),
    ("H+", "Z"), ("N", "L-"), ("H+", "L-"), ("L-", "H+"),
    ("N", "H+"), ("N", "H1"), ("N", "H+", "L-"),
    ("N", "L-", "H+"),
)


def finite_algebra():
    for tables in (EVEN, ODD3):
        assert all(abstract_action(name, P) in tables for name in NAMES for P in tables)
    assert all(abstract_action(name, EMPTY) in EVEN for name in NAMES)
    assert all(abstract_action("N", abstract_action("N", P)) == abstract_action("N", P)
               for P in ALL3)
    basis_reports = []
    for title, tables in (("all_b3mod4", ALL3), ("all_b1mod4", ALL1),
                          ("positive_even", EVEN), ("odd_b3mod4", ODD3)):
        images = [tuple(apply_word(word, P) for P in tables) for word in NORMALS]
        assert len(set(images)) == 20
        index = {image: i for i, image in enumerate(images)}
        closure = []
        for image in images:
            closure.append([index[tuple(abstract_action(name, P) for P in image)]
                            for name in NAMES])
        basis_reports.append({"basis": title, "tables": list(map(label, tables)),
                              "normal_form_images": [[label(P) for P in image] for image in images],
                              "left_generator_multiplication": closure})
    # Base three lacks the four constant intervals; all four actions are
    # nevertheless compositions of its five available boundary actions.
    replacement = {"Z": ("L-", "L-"), "L1": ("N", "L+"),
                   "H0": ("N", "H-"), "H1": ("H+", "H+")}
    for name, word in replacement.items():
        assert all(abstract_action(name, P) == apply_word(word, P) for P in ALL3)
    available3 = ("L-", "L+", "N", "H-", "H+")
    short3 = {}
    for length in range(4):
        for word in product(available3, repeat=length):
            image = tuple(apply_word(word, P) for P in ALL3)
            short3.setdefault(image, word)
    assert len(short3) == 20
    return {"generator_names": NAMES, "normal_forms_outer_first": NORMALS,
            "basis_audits": basis_reports, "base3_constant_replacements": replacement,
            "base3_every_transformation_has_at_most_three_pairs": True}


def observation(P):
    return 2 if P[0] else P[2]  # Z=0, O=1, first-overflow X=2.


def observation_quotient():
    transformations = {}
    for word in NORMALS:
        values = []
        for state in range(3):
            answers = {observation(apply_word(word, P)) for P in ALL3 if observation(P) == state}
            assert len(answers) == 1
            values.append(answers.pop())
        transformations.setdefault(tuple(values), word)
    assert set(transformations) == {(0, 1, 2), (0, 0, 0), (1, 1, 1),
                                    (2, 2, 2), (0, 1, 1), (1, 1, 2)}
    return {"observation": "X if epsilon0=1, otherwise eta01 in {Z=0,O=1}",
            "classes": {str(j): [label(P) for P in ALL3 if observation(P) == j] for j in range(3)},
            "distinct_quotient_transformations": [list(row) for row in transformations],
            "minimal_states_for_this_observation": 3,
            "minimality_reason": "The three states have distinct immediate observations."}


def summary_integer(digits, base):
    width = len(digits)
    B = base**width
    c = sum(d*base**j for j, d in enumerate(digits))
    r = sum(d*base**j for j, d in enumerate(reversed(digits)))
    answer = []
    for alpha in (0, 1):
        epsilon, v = divmod(c+r+alpha, B)
        rev, remaining = 0, v
        for _ in range(width):
            remaining, d = divmod(remaining, base)
            rev = base*rev+d
        assert not remaining
        answer.extend((epsilon, (v+rev)//B, (v+rev+1)//B))
    return tuple(answer)


def wrap_digits(A, center, base):
    low = min(A, base-1)
    return [low]+list(center)+[A-low]


def realization_recipes(base, odd):
    m = base//2
    if not odd:
        recipes = {
            "000000": ((0,), []), "000011": ((m, 0), []),
            "001011": ((m,), []), "011000": ((2*m, 0), []),
            "011011": ((2*m, m), []), "011100": ((2*m,), []),
            "100100": ((base, 0), []), "100101": ((3*m,), []),
            "100111": ((3*m+1, 0), []), "111100": ((2*m, 3*m+1), []),
            "111111": ((3*m+1,), []),
        }
    elif base % 4 == 1:
        q = (base-1)//4
        recipes = {
            "000000": ((), [0]), "000011": ((m,), [0]),
            "001011": ((), [q]), "011000": ((2*m,), [0]),
            "011011": ((2*m,), [q]), "011100": ((), [m]),
            "100100": ((base,), [0]), "100101": ((), [3*q]),
            "100111": ((3*m+1,), [0]), "111100": ((2*m,), [2*m]),
            "111111": ((), [2*m]),
        }
    else:
        q = (base-3)//4
        recipes = {
            "000000": ((0,), [0]), "000001": ((), [q]),
            "000011": ((m, 0), [0]), "011000": ((2*m, 0), [0]),
            "011001": ((2*m,), [q]), "011011": ((2*m, m, 0), [0]),
            "011100": ((), [m]), "100100": ((base, 0), [0]),
            "100111": ((3*m+1, 0), [0]), "101100": ((2*m,), [3*q+2]),
            "101111": ((), [3*q+2]), "111100": ((2*m, 4*m), [m]),
            "111111": ((4*m,), [m]),
        }
    result = {}
    for target, (pairs, center) in recipes.items():
        word = center
        for A in reversed(pairs):
            assert 0 <= A <= 2*base-2
            word = wrap_digits(A, word, base)
        assert all(0 <= d < base for d in word)
        assert summary_integer(word, base) == bits(target), (base, target, word)
        result[target] = word
    expected = ODD3 if odd and base % 4 == 3 else EVEN
    assert set(result) == set(map(label, expected))
    return result


def integer_controls():
    wrapped = words = 0
    for base in (3, 5, 7, 11):
        for width in range(4):
            for word in product(range(base), repeat=width):
                P = summary_integer(word, base)
                expected = {EMPTY} if not width else set(ODD3 if width % 2 and base % 4 == 3 else EVEN)
                assert P in expected
                for A in range(2*base-1):
                    assert summary_integer(wrap_digits(A, word, base), base) == wrap_formula(P, A, base)
                    wrapped += 1
                words += 1
    action_controls = recipes = 0
    for base in list(range(3, 130, 2))+[147, 515, 224691, 16*10**18+3]:
        states = ALL3 if base % 4 == 3 else ALL1
        m = base//2
        sums = range(2*base-1) if base <= 515 else sorted({0, m-2, m-1, m, m+1,
              2*m-1, 2*m, 2*m+1, 3*m-1, 3*m, 3*m+1, 3*m+2, 4*m})
        for A in sums:
            for P in states:
                assert wrap_formula(P, A, base) == abstract_action(action_name(A, base), P)
                action_controls += 1
        for odd in (False, True):
            recipes += len(realization_recipes(base, odd))
    # A uniform lack of temporal closure, checked at widely separated t.
    temporal = []
    for t in (1, 2, 9, 100, 10**18):
        b = 16*t+3
        assert summary_integer([0], b) == summary_integer([2*t], b) == bits("000000")
        assert summary_integer([1, 0], b) == bits("000000")
        assert summary_integer([8*t+1, 0], b) == bits("001011")
        temporal.append({"t": t, "base": b, "same_input_summary": "000000",
                         "Q0_summary": "000000", "Q_2t_summary": "001011"})
    return {"literal_center_words": words, "literal_wrapped_words": wrapped,
            "numeric_vs_symbolic_actions": action_controls,
            "attainment_recipes_checked": recipes, "temporal_counterexample_controls": temporal}


def main():
    result = {"status": "odd_inner_summary_spatial_monoid_exactly_classified",
              "empty_summary": label(EMPTY), "positive_even_tables": list(map(label, EVEN)),
              "odd_b1mod4_tables": list(map(label, EVEN)), "odd_b3mod4_tables": list(map(label, ODD3)),
              "finite_algebra": finite_algebra(), "ordinary_observation_quotient": observation_quotient(),
              "independent_integer_controls": integer_controls(),
              "even_bases_classified": False, "summary_autonomous_under_Q": False,
              "unbounded_proof": "docs/inner-carry-summary-monoid.md",
              "source_sha256": sha256(Path(__file__).read_bytes()).hexdigest()}
    REPORT.write_text(json.dumps(result, indent=2)+"\n")
    print(json.dumps({"report": str(REPORT.relative_to(ROOT)),
                      "full_monoid": 20, "ordinary_observation_states": 3,
                      "ordinary_observation_monoid": 6,
                      "controls": result["independent_integer_controls"]}))


if __name__ == "__main__":
    main()
