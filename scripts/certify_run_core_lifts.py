"""Certify universal core lifts with arbitrary internal constant-run lengths.

Formal word concatenation uses degree-two polynomials in u=b^m whose
coefficients lie in a free six-variable integer polynomial ring. Every
coefficient of all eight core equations is checked exactly, not sampled.
"""

from hashlib import sha256
import json
from pathlib import Path
import sys

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))
from lychrelf.run_core_lifts import palindromic_run_lift, run_lift_blocks
from lychrelf.core import reverse_add
from certify_universal_core_lifts import (
    Polynomial, check_word_coefficient_identities, core_chain, lift_blocks, value,
)


def constant(value):
    return [Polynomial.scalar(value) if isinstance(value, int) else value]


def add(left, right):
    result = [Polynomial.scalar(0) for _ in range(max(len(left), len(right)))]
    for row in (left, right):
        for i, coefficient in enumerate(row):
            result[i] = result[i] + coefficient
    while len(result) > 1 and not result[-1]:
        result.pop()
    return result


def negative(row):
    return [-coefficient for coefficient in row]


def multiply(left, right):
    result = [Polynomial.scalar(0) for _ in range(len(left)+len(right)-1)]
    for i, a in enumerate(left):
        for j, b in enumerate(right):
            result[i+j] = result[i+j] + a*b
    while len(result) > 1 and not result[-1]:
        result.pop()
    return result


def concatenate(segments):
    # Each segment stores (value, fixed-width reversal, base^width).
    v, r, p = constant(0), constant(0), constant(1)
    for nv, nr, np in segments:
        v, r, p = (add(multiply(v, np), nv),
                   add(multiply(nr, p), r), multiply(p, np))
    return v, r, p


def formal_checks():
    b, B, w, rw, rz, rf = [Polynomial.variable(i) for i in range(6)]
    z = w + b*rw + b-1-B
    f = z + rz + 1
    y = f + b*rf + b-1-b*B
    g = (b-1)*b*B + b*w
    ry = g-y-1
    tails = [(constant(v), constant(r), constant(p)) for v, r, p in
             ((w, rw, B), (z, rz, b*B), (f, rf, b*B), (y, ry, b*b*B))]

    def complement(segment):
        v, r, p = segment
        return add(add(p, constant(-1)), negative(v)), add(add(p, constant(-1)), negative(r)), p

    def run(offset, maximum):
        p = [Polynomial.scalar(0), b**offset]
        v = add(p, constant(-1)) if maximum else constant(0)
        return v, v, p

    W, Z, F, Y = tails
    patterns = {
        "A": [(W, run(1, False), complement(F), run(1, True)),
              (Z, run(0, True), complement(Y), run(0, False)),
              (F, run(1, False), complement(W), run(1, True)),
              (Y, run(0, True), complement(Z), run(0, False))],
        "B": [(W, run(2, False), complement(W), run(2, True)),
              (Z, run(1, True), complement(Z), run(1, False)),
              (F, run(1, False), complement(F), run(1, True)),
              (Y, run(0, True), complement(Y), run(0, False))],
    }
    records = []
    for kind, phases in patterns.items():
        blocks = [concatenate(parts) for parts in phases]
        assert all(block[2] == blocks[0][2] for block in blocks)
        words = [concatenate((block, tail)) for block, tail in zip(blocks, tails)]
        for phase, (v, r, power) in enumerate(words):
            if phase % 2 == 0:
                actual = add(add(v, multiply(constant(b), r)),
                             add(constant(b-1), negative(power)))
            else:
                actual = add(add(v, r), constant(1))
            expected = (words[phase+1][0] if phase < 3 else
                        add(multiply(constant((b-1)*b), words[0][2]),
                            multiply(constant(b), words[0][0])))
            difference = add(actual, negative(expected))
            assert not any(difference), (kind, phase)
            records.append({"lift": kind, "phase": phase,
                            "u_coefficients_checked": [0, 1, 2],
                            "nonzero_difference_terms": 0})
    return {"coefficient_ring_variables": list(Polynomial.VARIABLES),
            "extension_variable": "u=b^m, m>=0",
            "method": "Exact symbolic segment concatenation and fixed-width reversal; every coefficient of u^0,u^1,u^2 vanishes.",
            "identities": records, "coefficient_identities": 24}


def source_chains():
    small = ROOT / "results/parametric_core_bases_width11.json"
    new = ROOT / "results/discovered_shell_families.json"
    result = []
    for i, row in enumerate(json.loads(small.read_text())["accepting_paths"]):
        base = row["base_domain"]["minimum_base"]
        result.append({"source": str(small.relative_to(ROOT)), "index": i, "base": base,
                       "chain": core_chain(row["integer_witness"]["digits_most_first"], base)})
    for i, row in enumerate(json.loads(new.read_text())["records"]):
        base = row["base"]
        result.append({"source": str(new.relative_to(ROOT)), "index": i, "base": base,
                       "chain": core_chain(row["central_digits_most_first"]["W"], base)})
    return result, [small, new]


def main():
    formal = formal_checks()
    sources, input_paths = source_chains()
    samples, mixed, coefficient_checks = [], [], 0
    mixed_symbols = [[("A", 0), ("B", 1), ("A", 0)],
                     [("A", 1), ("A", 7), ("B", 2), ("A", 7), ("A", 1)],
                     [("B", 7), ("A", 2), ("A", 2), ("B", 7)]]
    for index, source in enumerate(sources):
        base, chain = source["base"], source["chain"]
        for kind in ("A", "B"):
            assert run_lift_blocks(chain, base, kind, 0) == lift_blocks(chain, base, kind)
            for m in (0, 1, 2, 7):
                blocks = run_lift_blocks(chain, base, kind, m)
                check_word_coefficient_identities(chain, blocks, base)
                coefficient_checks += 4
                for n in (0, 1, 2):
                    lifted = [block*n+tail for block, tail in zip(blocks, chain)]
                    assert core_chain(lifted[0], base) == lifted
                    samples.append({"source_index": index, "kind": kind, "extension": m,
                                    "repetitions": n, "core_width": len(lifted[0])})
        for symbols in mixed_symbols:
            lifted = palindromic_run_lift(chain, base, symbols)
            assert core_chain(lifted[0], base) == lifted
            mixed.append({"source_index": index, "symbols": symbols,
                          "core_width": len(lifted[0])})

    shell_records, transitions = [], 0
    for row in json.loads(input_paths[1].read_text())["records"]:
        base = row["base"]
        chain = core_chain(row["central_digits_most_first"]["W"], base)
        U, V, P, Q = [row["outer_digits_most_first"][key] for key in ("U", "V", "P", "Q")]
        for kind in ("A", "B"):
            for m in (0, 1, 7):
                blocks = run_lift_blocks(chain, base, kind, m)
                for n in (1, 2):
                    W, Z, F, Y = [block*n+tail for block, tail in zip(blocks, chain)]
                    for k in (1, 3):
                        phases = [U+[base-1]*k+W+[0]*k+V,
                                  P+[0]*(k-1)+Z+[base-1]*(k-1)+Q,
                                  U+[base-1]*k+F+[0]*k+V,
                                  P+[0]*(k-1)+Y+[base-1]*(k-1)+Q,
                                  U+[base-1]*(k+1)+W+[0]*(k+1)+V]
                        for before, after in zip(phases, phases[1:]):
                            assert before[0] != before[-1]
                            assert value(before, base)+value(before[::-1], base) == value(after, base)
                            assert list(reverse_add(before[::-1], base).result) == after[::-1]
                            transitions += 1
                shell_records.append({"base": base, "kind": kind, "extension": m,
                                      "block_width": len(blocks[0]),
                                      "base_seed_width": row["seed_k_1"]["digit_count"],
                                      "phase_blocks_most_first": blocks})
    report = {"status": "universal_run_extended_lifts_certified",
              "proof_document": "docs/run-core-lifts.md", "novelty_claimed": False,
              "sources_sha256": {str(p.relative_to(ROOT)): sha256(p.read_bytes()).hexdigest()
                                 for p in input_paths + [Path(__file__), ROOT/"lychrelf/run_core_lifts.py",
                                                        ROOT/"scripts/certify_universal_core_lifts.py"]},
              "formal_algebra": formal, "source_chains": sources,
              "source_bases": sorted({s["base"] for s in sources}),
              "integer_word_coefficient_identities_checked": coefficient_checks,
              "core_samples": samples, "mixed_samples": mixed,
              "full_shell_families": shell_records,
              "integer_and_digit_array_shell_transitions_checked": transitions,
              "scope": "Every base >=2 and every returning core; all m,n>=0 and all finite palindromes of run-lift symbols. Shell parameter k>=1 when a compatible nonpalindromic outer shell is supplied.",
              "limitations": ["No new accepting base follows from a lift.",
                              "Parameter injectivity and numerical orbit separation are not asserted.",
                              "Symbol palindromicity is sufficient, not claimed necessary."]}
    (ROOT / "results/run_core_lifts.json").write_text(json.dumps(report, indent=2)+"\n")
    print(json.dumps({"source_chains": len(sources), "source_bases": report["source_bases"],
                      "formal_coefficient_identities": 24, "coefficient_checks": coefficient_checks,
                      "core_samples": len(samples), "mixed_samples": len(mixed),
                      "shell_transitions": transitions}))


if __name__ == "__main__":
    main()
