"""Independent scalar, literal-digit, and symbolic proof checks for base4073906.

The producer is not imported. Formal concatenation uses X=b^k and C=b^(a-1)
as indeterminates, so no giant coefficient or decimal numeral is expanded.
"""

from array import array
from fractions import Fraction as F
from hashlib import sha256
import gzip
import json
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
BASE, WIDTH = 4073906, 791970
INPUT = "results/base4073906_shell_family.json"


def add(left, right, carry=0):
    low = array("I")
    for index in range(max(len(left), len(right))):
        a = left[-1-index] if index < len(left) else 0
        b = right[-1-index] if index < len(right) else 0
        carry, digit = divmod(a+b+carry, BASE)
        low.append(digit)
    if carry:
        low.append(carry)
    return low[::-1]


def digest(word):
    h = sha256()
    for i in range(0, len(word), 4096):
        h.update("".join(str(d)+"\n" for d in word[i:i+4096]).encode())
    return h.hexdigest()


def number(word):
    result = 0
    for digit in word:
        result = BASE*result+digit
    return result


def modular_certificate():
    modulus, order, index = 8147819, 3896772, 3104802
    factors = [2, 3, 11, 53, 557]
    assert 4*3*11*53*557 == order
    for q in factors:
        assert q >= 2 and all(q % d for d in range(2, int(q**0.5)+1))
    values = {q: pow(-2, order//q, modulus) for q in factors}
    assert pow(-2, order, modulus) == 1 and all(v != 1 for v in values.values())
    assert values[2] != modulus-1
    assert pow(-2, index, modulus) == 3 and 0 < index < order
    assert order-index == WIDTH
    assert pow(-2, 25780, 105739) == 1 and pow(3, 25780, 105739) == 54160 != 1
    return {"modulus": modulus, "exact_order": order, "log_three": index,
            "prime_divisor_order_checks": values, "minus_one_absent": True,
            "base52866_nonmembership_witness": 54160}


def plus(*polys):
    result = {}
    for poly in polys:
        for key, value in poly.items():
            result[key] = result.get(key, F(0))+value
    return {key: value for key, value in result.items() if value}


def shift(poly, x=0, c=0, factor=1):
    return {(i+x, j+c, name): value*factor for (i, j, name), value in poly.items()}


def constant(value):
    return {(0, 0, "1"): F(value)} if value else {}


def symbol(name):
    return {(0, 0, name): F(1)}


def literal(blocks, reverse=False):
    result = {}
    for kind, value, width in (blocks[::-1] if reverse else blocks):
        if kind == "outer":
            result = shift(result, c=1, factor=BASE if width == WIDTH else 1)
            result = plus(result, symbol("r"+value if reverse else value))
        elif kind == "core":
            result = shift(result, factor=BASE**len(value))
            result = plus(result, constant(number(value[::-1] if reverse else value)))
        else:
            scale = F(BASE)**width
            result = shift(result, x=1, factor=scale)
            assert value in (0, BASE-1)
            if value:
                result = plus(result, {(1, 0, "1"): scale}, constant(-1))
    return result


def reduce_outer(poly):
    # Exact rewrites of the four outer equations. All remaining variables
    # are free formal symbols, so a zero difference proves every coefficient.
    replacements = {
        "p": plus(symbol("u"), constant(1), shift(symbol("rv"), factor=BASE)),
        "t": plus(symbol("v"), symbol("ru")),
        "rp": plus({(0, 1, "1"): F(BASE)}, shift(symbol("ru"), factor=-1)),
        "rt": plus(shift(symbol("u"), factor=BASE-1), constant(BASE-2),
                   shift(symbol("rv"), factor=-BASE)),
    }
    result = {}
    for (i, j, name), value in poly.items():
        replacement = replacements.get(name, constant(1) if name == "1" else symbol(name))
        result = plus(result, shift(replacement, i, j, value))
    return result


def all_parameter_identities(core):
    W, Z, FW, Y = [core[name] for name in ("W", "Z", "F", "Y")]
    outer = lambda name, width: ("outer", name, width)
    middle = lambda word: ("core", word, len(word))
    run = lambda digit, offset=0: ("run", digit, offset)
    blocks = [
        [outer("u", WIDTH), run(BASE-1), middle(W), run(0), outer("v", WIDTH-1)],
        [outer("p", WIDTH), run(0, -1), middle(Z), run(BASE-1, -1), outer("t", WIDTH)],
        [outer("u", WIDTH), run(BASE-1), middle(FW), run(0), outer("v", WIDTH-1)],
        [outer("p", WIDTH), run(0, -1), middle(Y), run(BASE-1, -1), outer("t", WIDTH)],
    ]
    values = [literal(word) for word in blocks]
    reversals = [literal(word, True) for word in blocks]
    for phase in range(4):
        target = values[phase+1] if phase < 3 else {
            (i, j, name): value*BASE**i for (i, j, name), value in values[0].items()}
        difference = plus(values[phase], reversals[phase], shift(target, factor=-1))
        assert reduce_outer(difference) == {}, phase
    encode = lambda p: [[i, j, name, str(value)] for (i, j, name), value in sorted(p.items())]
    return {"domain": "every integer k>=1; X=b^k and C=b^(a-1)",
            "literal_value_polynomials": [encode(p) for p in values],
            "literal_reversal_polynomials": [encode(p) for p in reversals],
            "all_parameter_transition_identities": 4,
            "method": "Independent formal block concatenation and exact reduction by the four outer equations."}


def main():
    data = json.loads((ROOT/INPUT).read_text())
    assert data["status"] == "base4073906_all_parameter_ordinary_lychrel_family_certified"
    for name, expected in data["sources_sha256"].items():
        assert sha256((ROOT/name).read_bytes()).hexdigest() == expected, name
    seed_path = data["seed_digits_file"]
    assert sha256((ROOT/seed_path).read_bytes()).hexdigest() == data["seed_digits_file_sha256"]
    with gzip.open(ROOT/seed_path, "rt", encoding="ascii") as source:
        seed = array("I", (int(line) for line in source))
    assert len(seed) == 1583958 and all(0 <= digit < BASE for digit in seed)
    assert digest(seed) == data["seed"]["ascii_line_fingerprint"]
    U, V = seed[:WIDTH], seed[-(WIDTH-1):]
    core = data["core_words"]
    assert seed[WIDTH] == BASE-1 and list(seed[WIDTH+1:WIDTH+18]) == core["W"]
    assert seed[WIDTH+18] == 0
    scalar, previous_parity, scalar_hash = BASE//2-1, 0, sha256()
    for index in range(WIDTH-2):
        parity = scalar % 2
        numerator = scalar+parity-4*previous_parity
        assert numerator % 2 == 0 and U[WIDTH-2-index] == numerator//2
        assert 0 < scalar <= 2*BASE
        assert (scalar == 2*BASE-2) == (index == WIDTH-3)
        scalar_hash.update((str(scalar)+"\n").encode())
        scalar, previous_parity = (2*BASE-2-scalar+(2*BASE+7)*parity)//2, parity
    assert scalar_hash.hexdigest() == data["outer_scalar_ascii_fingerprint"]
    assert U[0] == 1 and U[-1] == BASE//2-1
    P = add(U, V[::-1]+array("I", [0]), 1)
    Q = add(V, U[::-1])
    assert len(P) == len(Q) == WIDTH
    assert add(P, Q[::-1], 1) == add(U, array("I"), 1)+array("I", [0])
    assert add(P[::-1], U[::-1]) == array("I", [1])+array("I", [0])*WIDTH
    for name, word in zip(("U", "V", "P", "Q"), (U, V, P, Q)):
        assert digest(word) == data["outer_words"][name]["ascii_line_fingerprint"]
        assert len(word) == data["outer_words"][name]["digits"]
    assert (U[0], V[-1], P[0], Q[-1]) == (1, BASE-3, BASE-1, BASE-2)
    words = [core[name] for name in ("W", "Z", "F", "Y", "G")]
    assert list(map(len, words)) == [17, 18, 18, 19, 19]
    for phase, (left, right) in enumerate(zip(words, words[1:])):
        x, r = number(left), number(left[::-1])
        target = x+BASE*r+BASE-1-BASE**len(left) if phase % 2 == 0 else x+r+1
        assert target == number(right) and all(0 <= digit < BASE for digit in right)
    assert words[-1] == [BASE-1]+words[0]+[0]
    algebra = all_parameter_identities(core)
    zero, maximum = array("I", [0]), array("I", [BASE-1])
    controls = 0
    for k in (1, 3):
        phases = [U+maximum*k+array("I", words[0])+zero*k+V,
                  P+zero*(k-1)+array("I", words[1])+maximum*(k-1)+Q,
                  U+maximum*k+array("I", words[2])+zero*k+V,
                  P+zero*(k-1)+array("I", words[3])+maximum*(k-1)+Q,
                  U+maximum*(k+1)+array("I", words[0])+zero*(k+1)+V]
        for left, right in zip(phases, phases[1:]):
            assert left[0] and left[0] != left[-1] and add(left, left[::-1]) == right
            controls += 1
        if k == 1:
            assert phases[0] == seed
    sources = (INPUT, seed_path, "scripts/validate_base4073906_shell.py",
               "docs/base4073906-shell-family.md", "results/terminal_core_layers_validation.json")
    result = {
        "status": "independent_large_seed_and_all_parameter_family_verified",
        "base": BASE, "modular_order_certificate": modular_certificate(),
        "outer_scalar_states_reconstructed": WIDTH-2, "outer_column_equations": 4,
        "core_half_steps": 4, "seed_digits_verified": len(seed), "symbolic": algebra,
        "finite_parameters": [1, 3], "ordinary_column_transitions": controls,
        "nonpalindrome_endpoints_checked": [[1, BASE-3], [BASE-1, BASE-2]],
        "sources_sha256": {name: sha256((ROOT/name).read_bytes()).hexdigest() for name in sources},
        "scope": "The complete stored seed, exact modular and column identities, four symbolic all-k transitions, and unequal endpoints establish ordinary Lychrel families for all k>=1. Finite full-word controls are separate transcription checks.",
    }
    (ROOT/"results/base4073906_shell_validation.json").write_text(json.dumps(result, indent=2)+"\n")
    print(json.dumps({"status": result["status"], "base": BASE,
                      "seed_digits": len(seed), "symbolic_transitions": 4,
                      "ordinary_column_controls": controls}), flush=True)


if __name__ == "__main__":
    main()
