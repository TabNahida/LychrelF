"""Audit invariant separation and the mixed-core width generating function."""

from collections import Counter
from fractions import Fraction
import json
from pathlib import Path

from certify_universal_core_lifts import core_chain, lift_blocks, value


def main():
    base = 1286
    chain = core_chain([322, 722, 20, 528, 20, 722, 322], base)
    blocks = {symbol: lift_blocks(chain, base, symbol) for symbol in "AB"}
    symbol_words = []
    for length in range(8):
        for bits in range(2**((length + 1) // 2)):
            half = "".join("AB"[(bits >> i) & 1] for i in range((length + 1) // 2))
            symbols = half + (half[:-1] if length % 2 else half)[::-1]
            assert symbols == symbols[::-1]
            symbol_words.append(symbols)
    invariants, counts, records = set(), Counter(), []
    for symbols in symbol_words:
        for phase in (0, 2):
            digits = sum((blocks[symbol][phase] for symbol in symbols), []) + chain[phase]
            width, number = len(digits), value(digits, base)
            invariant = Fraction((base**width - number)**2, base**width)
            assert invariant not in invariants
            invariants.add(invariant)
            if phase == 0:
                counts[width] += 1
                records.append({"symbols": symbols, "core_width": width})
    maximum = max(counts)
    # Eight symbols require at least 8*17+7=143 digits, so every
    # coefficient through the sampled maximum 133 is covered completely.
    assert maximum < 8 * 17 + 7
    expected = [0] * (maximum + 1)
    for width in range(maximum + 1):
        expected[width] = (int(width in (7, 24, 25))
                           + (expected[width - 34] if width >= 34 else 0)
                           + (expected[width - 36] if width >= 36 else 0))
    assert all(counts[width] == expected[width] for width in range(maximum + 1))
    result = {
        "status": "mixed_core_tail_separation_finite_audit_passed",
        "proof_document": "docs/base1286-mixed-tail-separation.md",
        "script": "scripts/check_base1286_tail_separation.py",
        "symbol_palindromes_checked": len(symbol_words),
        "even_phase_invariants_checked": len(invariants), "maximum_symbol_width": 7,
        "maximum_core_width_checked": maximum,
        "core_counts_by_width": dict(sorted(counts.items())), "examples": records,
        "scope": "Finite arithmetic audit; unrestricted pairwise exact-tail separation and generating function use the proof document.",
    }
    Path("results/base1286_mixed_tail_separation.json").write_text(json.dumps(result, indent=2) + "\n")
    print(json.dumps({k: v for k, v in result.items() if k not in ("examples", "core_counts_by_width")}))


if __name__ == "__main__":
    main()
