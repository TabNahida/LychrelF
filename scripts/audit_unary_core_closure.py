"""Exact bounded closure of the older unary constructors in base 26.

Allow arbitrary source phases, every palindromic run-lift symbol sequence,
both earlier unary insertions, and primitive normalization after each step.
The proof of the finite phase/width bounds is in shared-core-codec.md.
"""

from hashlib import sha256
import json
from pathlib import Path
import sys

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))

from certify_shared_core_grammar import core_image, digits, number
from certify_universal_core_insertions import insertion_words
from lychrelf.run_core_lifts import palindromic_run_lift
from lychrelf.shared_core_codec import SharedCoreCodec
from validate_shared_core_grammar import compressed_language


def core_chain(W, base):
    W = tuple(W)
    Z = digits(number(W, base) + base * number(W[::-1], base) + base - 1 - base ** len(W), len(W) + 1, base)
    F = core_image(W, base)
    Y = digits(number(F, base) + base * number(F[::-1], base) + base - 1 - base ** len(F), len(F) + 1, base)
    return W, Z, F, Y


def normalize(word, base):
    word, removed = tuple(word), 0
    while word[-1] == 0:
        assert word[0] == base - 1
        word, removed = word[1:-1], removed + 2
    if word[-1] == base // 2:
        second = core_image(word, base)
        assert second[0] == base - 1 and second[-1] == 0
        word, removed = second[1:-1], removed + 1
    assert word[-1] == (base + 2) // 4
    return word, removed


def run_palindromes(minimum_block_width, budget):
    """All nonempty palindromes with one A/B symbol of every allowed weight."""
    rows = [[] for _ in range(budget + 1)]
    rows[0].append(())

    def symbol(weight):
        delta = weight - minimum_block_width
        return ("B" if delta % 2 else "A", delta // 2)

    for weight in range(1, budget + 1):
        if weight >= minimum_block_width:
            rows[weight].append((symbol(weight),))
        for outer_weight in range(minimum_block_width, weight // 2 + 1):
            s = symbol(outer_weight)
            rows[weight].extend((s,) + inner + (s,) for inner in rows[weight - 2 * outer_weight])
    return [palindrome for row in rows for palindrome in row if palindrome]


def audit(bound=40):
    codec = SharedCoreCodec(26)
    grammar = compressed_language(codec.W, codec.F, codec.base, bound)
    generated = {codec.W: {"kind": "seed"}}
    operations_checked = 0
    for width in range(codec.ell, bound + 1):
        for V in sorted(grammar["X"][width]):
            if V not in generated:
                continue
            phase = V
            for j in range(max(0, (bound - 3 * width - 3) // 2 + 1)):
                source = core_chain(phase, codec.base)
                for symbols in run_palindromes(2 * len(phase) + 3, bound - width):
                    out, removed = normalize(palindromic_run_lift(source, codec.base, symbols)[0], codec.base)
                    assert removed == j
                    assert len(out) <= bound and out in grammar["X"][len(out)]
                    generated.setdefault(out, {"source": V, "phase": j, "kind": "run", "symbols": symbols})
                    operations_checked += 1
                if 5 * width + 4 * j + 7 <= bound:
                    for kind in ("I", "II"):
                        out, removed = normalize(insertion_words(source, codec.base, kind)[0], codec.base)
                        assert removed == j
                        assert len(out) == 5 * width + 4 * j + 7 and out in grammar["X"][len(out)]
                        generated.setdefault(out, {"source": V, "phase": j, "kind": kind})
                        operations_checked += 1
                phase = core_image(phase, codec.base)
    first = next(n for n in range(bound + 1) if grammar["X"][n] - generated.keys())
    missing = sorted(grammar["X"][first] - generated.keys())
    assert first == 23 and {codec.decode(word) for word in missing} == {"L11L", "LL11"}
    return {"base": codec.base, "bound": bound, "generated_primitive_count": len(generated),
            "all_primitive_count": sum(map(len, grammar["X"])),
            "constructor_applications_checked": operations_checked,
            "first_missing_width": first,
            "at_first_missing_width": {"all": len(grammar["X"][first]),
                                       "generated": sum(len(word) == first for word in generated)},
            "missing_words": [{"word": word, "composition_code": codec.decode(word)} for word in missing],
            "generated_width_counts": [sum(len(word) == n for word in generated) for n in range(bound + 1)],
            "all_primitive_width_counts": [len(row) for row in grammar["X"]],
            "derivations": [{"word": word, "composition_code": codec.decode(word), **derivation}
                            for word, derivation in sorted(generated.items(), key=lambda item: (len(item[0]), item[0]))]}


def main():
    row = audit()
    sources = ("scripts/audit_unary_core_closure.py", "scripts/certify_shared_core_grammar.py",
               "scripts/validate_shared_core_grammar.py", "scripts/certify_universal_core_insertions.py",
               "lychrelf/run_core_lifts.py", "lychrelf/shared_core_codec.py", "results/shared_core_grammar.json")
    report = {"status": "older_unary_construction_closure_is_a_strict_subset",
              "sources_sha256": {path: sha256((ROOT / path).read_bytes()).hexdigest() for path in sources},
              "scope": "Complete closure within the stated width bound by strictly increasing primitive widths and proved source-phase bounds. The first obstruction also has an explicit width argument in the documentation.",
              "row": row}
    (ROOT / "results/unary_core_closure.json").write_text(json.dumps(report, indent=2) + "\n")
    print(json.dumps({key: row[key] for key in ("base", "bound", "generated_primitive_count", "all_primitive_count", "constructor_applications_checked", "first_missing_width")}))


if __name__ == "__main__":
    main()
