"""Construct a large ordinary Lychrel family using linear-time digit arithmetic.

No giant numeral is converted to an integer or a decimal encoding. The
all-parameter proof uses four exact outer equations and a small core return.
"""

from array import array
from hashlib import sha256
import gzip
import json
from pathlib import Path
import sys

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))
from probe_outer_bases import arithmetic_criterion

BASE, OUTER_WIDTH = 4073906, 791970
SEED = "results/base4073906_seed_digits.txt.gz"


def line_chunks(word, chunk=8192):
    for offset in range(0, len(word), chunk):
        yield ("\n".join(map(str, word[offset:offset+chunk]))+"\n").encode()


def word_record(word):
    digest = sha256()
    for chunk in line_chunks(word):
        digest.update(chunk)
    return {"digits": len(word), "ascii_line_fingerprint": digest.hexdigest(),
            "first_16": list(word[:16]), "last_16": list(word[-16:])}


def add_words(words, base, width, one=0):
    result, carry = array("I", [0])*width, one
    for j in range(1, width+1):
        total = carry+sum(word[-j] for word in words if j <= len(word))
        carry, result[-j] = divmod(total, base)
    assert carry == 0
    return result


def subtract_one(left, right, base):
    assert len(left) == len(right)
    result, borrow = array("I", [0])*len(left), 1
    for j in range(1, len(left)+1):
        value = left[-j]-right[-j]-borrow
        borrow = int(value < 0)
        result[-j] = value+borrow*base
    assert borrow == 0
    return result


def reverse_add(word, base):
    result, carry = array("I", [0])*len(word), 0
    for j in range(len(word)):
        carry, result[-1-j] = divmod(word[-1-j]+word[j]+carry, base)
    return array("I", [carry])+result if carry else result


def outer_words(base=BASE, width=OUTER_WIDTH):
    half, d, e, c = base//2, base//4, 0, 0
    backward, scalar_digest = array("I"), sha256()
    for index in range(width-2):
        scalar = 2*d+4*e-c
        assert 0 <= d < base and e in (0, 1) and c in (0, 1)
        assert 0 < scalar <= 2*base
        assert (scalar == 2*base-2) == (index == width-3)
        backward.append(d)
        scalar_digest.update((str(scalar)+"\n").encode())
        if index != width-3:
            d, e, c = half*(1+c)-e-(d+1)//2, c, 1-d%2
    U = array("I", [1])+backward[::-1]+array("I", [half-1])
    P = array("I", (base-1-digit for digit in U))
    P[0] += 1
    difference = subtract_one(P, U, base)
    assert difference[-1] == 0
    V = difference[:-1][::-1]
    Q = add_words([V, U[::-1]], base, width)
    assert P == add_words([U, V[::-1]+array("I", [0])], base, width, 1)
    assert Q == add_words([V, U[::-1]], base, width)
    assert add_words([P, Q[::-1]], base, width+1, 1) == add_words([U], base, width, 1)+array("I", [0])
    assert add_words([P[::-1], U[::-1]], base, width+1) == array("I", [1])+array("I", [0])*width
    assert (U[0], V[-1], P[0], Q[-1]) == (1, base-3, base-1, base-2)
    return (U, V, P, Q), scalar_digest.hexdigest()


def core_words(word, base):
    def value(digits):
        out = 0
        for digit in digits:
            out = base*out+digit
        return out

    def digits(number, width):
        out = [0]*width
        for j in range(width):
            number, out[-1-j] = divmod(number, base)
        assert number == 0
        return out

    words = [list(word)]
    for phase in range(4):
        current = words[-1]
        x, r, width = value(current), value(current[::-1]), len(current)
        target = x+base*r+base-1-base**width if phase % 2 == 0 else x+r+1
        words.append(digits(target, width+1 if phase % 2 == 0 else width))
    assert words[-1] == [base-1]+words[0]+[0]
    return words


def phase_words(outer, core, parameter, base=BASE):
    U, V, P, Q = outer
    W, Z, F, Y, _ = [array("I", word) for word in core]
    zero, maximum = array("I", [0]), array("I", [base-1])
    return [U+maximum*parameter+W+zero*parameter+V,
            P+zero*(parameter-1)+Z+maximum*(parameter-1)+Q,
            U+maximum*parameter+F+zero*parameter+V,
            P+zero*(parameter-1)+Y+maximum*(parameter-1)+Q,
            U+maximum*(parameter+1)+W+zero*(parameter+1)+V]


def main():
    source = "results/terminal_core_layers_width17.json"
    data = json.loads((ROOT/source).read_text())
    assert data["cap"] is None and data["minimum_widths_proved"]
    witness = min((r for r in data["accepting_paths"] if r["integer_witness"]["base"] == BASE),
                  key=lambda r: r["width"])
    assert witness["width"] == 17
    criterion = arithmetic_criterion(BASE)
    assert criterion["outer_shell_exists"] and criterion["minimum_prefix_width"] == OUTER_WIDTH
    rejected = arithmetic_criterion(52866)
    assert not rejected["outer_shell_exists"]
    outer, scalar_digest = outer_words()
    core = core_words(witness["integer_witness"]["digits_most_first"], BASE)
    checked = 0
    for k in (1, 2):
        words = phase_words(outer, core, k)
        for before, after in zip(words, words[1:]):
            assert before[0] != before[-1] and reverse_add(before, BASE) == after
            checked += 1
        if k == 1:
            seed = words[0]
            assert len(seed) == 1583958
            seed_record = word_record(seed)
            with (ROOT/SEED).open("wb") as raw:
                with gzip.GzipFile(filename="", mode="wb", fileobj=raw, mtime=0) as compressed:
                    for chunk in line_chunks(seed):
                        compressed.write(chunk)
    sources = (source, "scripts/certify_base4073906_shell.py", "scripts/probe_outer_bases.py",
               "docs/outer-base-arithmetic.md", "docs/discovered-shell-families.md",
               "docs/base4073906-shell-family.md")
    result = {
        "status": "base4073906_all_parameter_ordinary_lychrel_family_certified",
        "base": BASE, "outer_prefix_width": OUTER_WIDTH, "core_width": 17,
        "minimum_shell_parameter": 1, "novelty_claimed": False,
        "outer_arithmetic_certificate": criterion,
        "outer_scalar_states": OUTER_WIDTH-2, "outer_scalar_ascii_fingerprint": scalar_digest,
        "outer_words": {name: word_record(word) for name, word in zip(("U", "V", "P", "Q"), outer)},
        "four_outer_integer_equations_checked_by_columns": True,
        "core_words": dict(zip(("W", "Z", "F", "Y", "G"), core)),
        "nonpalindrome_endpoint_pairs": [[1, BASE-3], [BASE-1, BASE-2]],
        "phase_parameters_checked": [1, 2], "ordinary_column_transitions": checked,
        "seed": seed_record, "seed_digits_file": SEED,
        "seed_digits_file_sha256": sha256((ROOT/SEED).read_bytes()).hexdigest(),
        "seed_format": "Gzip of ASCII decimal digit values in base4073906, most significant first, one value and newline per digit; no header.",
        "other_new_core_base_outer_obstruction": rejected,
        "proof_document": "docs/base4073906-shell-family.md",
        "sources_sha256": {name: sha256((ROOT/name).read_bytes()).hexdigest() for name in sources},
        "scope": "Every shell parameter k>=1, with four exact literal transitions and unequal endpoints in all phases. Minimum core width is for the specified return architecture; no globally shortest seed, literature novelty, or decimal Lychrel claim is made.",
        "representation": "The full first seed is stored as digits and a finite recurrence specifies every family member. Giant integer reversal, decimal conversion, and expanded giant polynomial coefficients are unnecessary.",
    }
    (ROOT/"results/base4073906_shell_family.json").write_text(json.dumps(result, indent=2)+"\n")
    print(json.dumps({"status": result["status"], "base": BASE, "seed_digits": len(seed),
                      "outer_width": OUTER_WIDTH, "column_transitions": checked}), flush=True)


if __name__ == "__main__":
    main()
