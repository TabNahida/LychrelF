"""Certify two all-base block lifts of every exact returning core.

The unrestricted statement is proved in docs/universal-core-lifts.md.
This script checks its eight coefficient identities in a free polynomial
ring, then audits the displayed word constructions by integer arithmetic.
"""

from collections import Counter, deque
import hashlib
import json
from pathlib import Path
import sys

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))

from lychrelf.core import reverse_add
from validate_core_return_automaton import independent_edges


class Polynomial(dict):
    """Sparse integer polynomial in b, B, w, rw, rz, rf."""

    VARIABLES = ("b", "B", "w", "rw", "rz", "rf")
    ZERO = (0,) * len(VARIABLES)

    @classmethod
    def scalar(cls, value):
        return cls({cls.ZERO: value} if value else {})

    @classmethod
    def variable(cls, index):
        powers = list(cls.ZERO)
        powers[index] = 1
        return cls({tuple(powers): 1})

    def __add__(self, other):
        if isinstance(other, int):
            other = self.scalar(other)
        result = Counter(self)
        for term, coefficient in other.items():
            result[term] += coefficient
        return Polynomial({term: c for term, c in result.items() if c})

    __radd__ = __add__

    def __neg__(self):
        return Polynomial({term: -c for term, c in self.items()})

    def __sub__(self, other):
        return self + (-other)

    def __rsub__(self, other):
        return -self + other

    def __mul__(self, other):
        if isinstance(other, int):
            other = self.scalar(other)
        result = Counter()
        for left, a in self.items():
            for right, c in other.items():
                result[tuple(x + y for x, y in zip(left, right))] += a * c
        return Polynomial({term: c for term, c in result.items() if c})

    __rmul__ = __mul__

    def __pow__(self, exponent):
        assert exponent >= 0
        result = self.scalar(1)
        for _ in range(exponent):
            result = result * self
        return result


def formal_coefficient_checks():
    b, B, w, rw, rz, rf = [Polynomial.variable(i) for i in range(6)]
    z = w + b * rw + b - 1 - B
    f = z + 1 + rz
    y = f + b * rf + b - 1 - b * B
    g = (b - 1) * b * B + b * w
    ry = g - y - 1
    tails = [w, z, f, y]
    tail_reversals = [rw, rz, rf, ry]
    tail_powers = [B, b * B, b * B, b**2 * B]
    r_a, r_b = b**3 * B**2, b**4 * B**2
    patterns = {
        "A": (r_a,
              [b**3 * B * w + b**2 * B - b * f - 1,
               b**2 * B * (z + 1) - y - 1,
               b**2 * B * f + b * B - b * w - 1,
               b * B * (y + 1) - z - 1],
              [r_a - b * B * (1 + rf) + rw,
               r_a - b * B * (1 + ry) + rz,
               r_a - b**2 * B * (1 + rw) + rf,
               r_a - b**2 * B * (1 + rz) + ry]),
        "B": (r_b,
              [(b**4 * B - b**2) * w + b**2 * B - 1,
               (b**3 * B - b) * (z + 1),
               (b**3 * B - b) * f + b**2 * B - 1,
               (b**2 * B - 1) * (y + 1)],
              [r_b - b**2 * B * (1 + rw) + rw,
               b**3 * B**2 - b**2 * B * rz - b * B + rz,
               r_b - b**2 * B * (1 + rf) + rf,
               r_b - b**2 * B * (1 + ry) + ry]),
    }
    records = []
    for name, (r, blocks, reverse_blocks) in patterns.items():
        for step in range(4):
            constant = tails[step]
            coefficient = blocks[step] * tail_powers[step]
            reverse_constant = tail_reversals[step]
            reverse_coefficient = reverse_constant * (r - 1) + reverse_blocks[step]
            if step % 2 == 0:
                constant += b * reverse_constant + b - 1 - tail_powers[step]
                coefficient += b * reverse_coefficient - tail_powers[step] * (r - 1)
            else:
                constant += reverse_constant + 1
                coefficient += reverse_coefficient
            expected_constant = tails[step + 1] if step < 3 else g
            expected_coefficient = (blocks[step + 1] * tail_powers[step + 1]
                                    if step < 3 else
                                    (b - 1) * b * B * (r - 1) + b * B * blocks[0])
            assert constant == expected_constant, (name, step, "constant")
            assert coefficient == expected_coefficient, (name, step, "coefficient")
            records.append({"lift": name, "step": step,
                            "constant_difference_terms": 0,
                            "geometric_sum_coefficient_difference_terms": 0})
    return {"free_ring_variables": list(Polynomial.VARIABLES),
            "method": "Substitute the four original core identities, then compare sparse integer polynomials.",
            "identities": records}


def value(word, base):
    number = 0
    for digit in word:
        assert 0 <= digit < base
        number = number * base + digit
    return number


def digits(number, base, width):
    assert 0 <= number < base**width
    result = []
    for _ in range(width):
        number, digit = divmod(number, base)
        result.append(digit)
    return result[::-1]


def core_chain(word, base):
    ell, w = len(word), value(word, base)
    z = w + base * value(word[::-1], base) + base - 1 - base**ell
    Z = digits(z, base, ell + 1)
    f = z + 1 + value(Z[::-1], base)
    F = digits(f, base, ell + 1)
    y = f + base * value(F[::-1], base) + base - 1 - base**(ell + 1)
    Y = digits(y, base, ell + 2)
    g = y + 1 + value(Y[::-1], base)
    assert digits(g, base, ell + 2) == [base - 1] + word + [0]
    return [word, Z, F, Y]


def lift_blocks(chain, base, kind):
    W, Z, F, Y = chain
    M = [base - 1]
    complement = lambda word: [base - 1 - digit for digit in word]
    if kind == "A":
        blocks = [W + [0] + complement(F) + M, Z + complement(Y),
                  F + [0] + complement(W) + M, Y + complement(Z)]
    else:
        assert kind == "B"
        blocks = [W + [0, 0] + complement(W) + M * 2,
                  Z + M + complement(Z) + [0],
                  F + [0] + complement(F) + M, Y + complement(Y)]
    assert len({len(block) for block in blocks}) == 1
    return blocks


def check_word_coefficient_identities(chain, blocks, base):
    """Derive block/reversal values from actual words, independently of formulas."""
    r = base**len(blocks[0])
    coeffs = [(value(tail, base), value(block, base) * base**len(tail))
              for tail, block in zip(chain, blocks)]
    revs = [(value(tail[::-1], base), value(tail[::-1], base) * (r - 1)
             + value(block[::-1], base)) for tail, block in zip(chain, blocks)]
    for step in range(4):
        c, a = coeffs[step]
        rc, ra = revs[step]
        if step % 2 == 0:
            power = base**len(chain[step])
            actual = (c + base * rc + base - 1 - power,
                      a + base * ra - power * (r - 1))
        else:
            actual = (c + rc + 1, a + ra)
        target = (coeffs[step + 1] if step < 3 else
                  ((base - 1) * base**(len(chain[0]) + 1) + base * coeffs[0][0],
                   (base - 1) * base**(len(chain[0]) + 1) * (r - 1) + base * coeffs[0][1]))
        assert actual == target


def discover_base1286_loop(row, expected_high_block):
    """Reproduce the small directed loop synthesis that suggested lift A."""
    base = 1286
    initial_record = row["symbolic_state_path"][0]
    coordinates = []
    for key in ("low_digit", "high_image_digit"):
        a, c, denominator = initial_record[key]
        coordinate, remainder = divmod(a * base + c, denominator)
        assert remainder == 0
        coordinates.append(coordinate)
    initial = tuple(coordinates + initial_record["carries"])
    queue, parents, incoming = deque([initial]), {initial: None}, {}
    path = None
    while queue and len(parents) < 50000:
        source = queue.popleft()
        for edge in sorted(independent_edges(base, source)):
            target = edge[0]
            if target == initial:
                path = [edge]
                state = source
                while state != initial:
                    path.append(incoming[state])
                    state = parents[state]
                path.reverse()
                break
            if target not in parents:
                parents[target], incoming[target] = source, edge
                queue.append(target)
        if path is not None:
            break
    assert path is not None
    assert [edge[2] for edge in path] == expected_high_block
    return {"method": "Shortest directed return to the fixed initial numeric state; no symbolic width search.",
            "discovered_states_before_stopping": len(parents),
            "loop_length": len(path), "initial_state": list(initial),
            "edges": [{"target": list(target), "low_digit": low,
                       "high_digit": high, "even_center_accepting": even}
                      for target, low, high, even in path],
            "scope": "A positive loop witness only; this is not a complete base-1286 graph."}


def base1286_shell_checks(source_rows):
    row = next(r for r in source_rows if r["base_domain"]["minimum_base"] == 1286
               and r["width"] == 7)
    base = 1286
    chain = core_chain(row["integer_witness"]["digits_most_first"], base)
    shell_source = ROOT / "results/base1286_shell_family.json"
    shell = json.loads(shell_source.read_text())
    outer = shell["outer_digits_most_first"]
    U, V, P, Q = [outer[key] for key in ("U", "V", "P", "Q")]
    count, records = 0, []
    for kind in ("A", "B"):
        blocks = lift_blocks(chain, base, kind)
        records.append({"lift": kind, "block_width": len(blocks[0]),
                        "phase_blocks_most_first": dict(zip(("W", "Z", "F", "Y"), blocks)),
                        "core_width": f"{len(blocks[0])}*n+7",
                        "seed_width_at_k_1": f"{len(blocks[0])}*n+2416"})
        for n in (0, 1, 2, 7):
            W, Z, F, Y = [block * n + tail for block, tail in zip(blocks, chain)]
            for k in (1, 2, 5):
                phases = [U + [base - 1] * k + W + [0] * k + V,
                          P + [0] * (k - 1) + Z + [base - 1] * (k - 1) + Q,
                          U + [base - 1] * k + F + [0] * k + V,
                          P + [0] * (k - 1) + Y + [base - 1] * (k - 1) + Q,
                          U + [base - 1] * (k + 1) + W + [0] * (k + 1) + V]
                for before, after in zip(phases, phases[1:]):
                    assert before[0] != before[-1]
                    number = value(before, base)
                    assert number + value(before[::-1], base) == value(after, base)
                    assert list(reversed(reverse_add(list(reversed(before)), base).result)) == after
                    count += 1
    return {"base": base, "original_core_most_first": chain[0],
            "outer_source": str(shell_source.relative_to(ROOT)),
            "outer_source_sha256": hashlib.sha256(shell_source.read_bytes()).hexdigest(),
            "families": records, "integer_and_independent_digit_array_transitions_checked": count,
            "initial_positive_loop_discovery": discover_base1286_loop(row, lift_blocks(chain, base, "A")[0]),
            "n_samples": [0, 1, 2, 7], "k_samples": [1, 2, 5],
            "nonpalindrome_endpoint_pairs": [[1, base - 3], [base - 1, base - 2]],
            "all_parameter_domain": "n >= 0 and k >= 1"}


def main():
    source = ROOT / "results/parametric_core_bases_width11.json"
    rows = json.loads(source.read_text())["accepting_paths"]
    formal = formal_coefficient_checks()
    samples, mixed_samples, coefficient_checks = [], [], 0
    for index, row in enumerate(rows):
        base = row["base_domain"]["minimum_base"]
        chain = core_chain(row["integer_witness"]["digits_most_first"], base)
        for kind in ("A", "B"):
            blocks = lift_blocks(chain, base, kind)
            check_word_coefficient_identities(chain, blocks, base)
            coefficient_checks += 4
            for n in (0, 1, 2, 7):
                lifted = [block * n + tail for block, tail in zip(blocks, chain)]
                assert core_chain(lifted[0], base) == lifted
                samples.append({"source_index": index, "base": base, "lift": kind,
                                "n": n, "core_width": len(lifted[0])})
        choices = {kind: lift_blocks(chain, base, kind) for kind in ("A", "B")}
        for symbols in ("ABA", "BAB", "ABBA", "AABAA", "BAAAB", "ABBABBA"):
            assert symbols == symbols[::-1]
            lifted = [sum((choices[symbol][phase] for symbol in symbols), []) + tail
                      for phase, tail in enumerate(chain)]
            assert core_chain(lifted[0], base) == lifted
            mixed_samples.append({"source_index": index, "base": base,
                                  "block_symbols": symbols, "core_width": len(lifted[0])})
    report = {"status": "universal_core_block_lifts_verified",
              "proof_document": "docs/universal-core-lifts.md", "novelty_claimed": False,
              "source": str(source.relative_to(ROOT)),
              "source_sha256": hashlib.sha256(source.read_bytes()).hexdigest(),
              "all_base_formal_algebra": formal, "source_path_count": len(rows),
              "source_bases": sorted({r["base_domain"]["minimum_base"] for r in rows}),
              "integer_word_coefficient_identities_checked": coefficient_checks,
              "lifted_core_instances_checked": len(samples), "samples": samples,
              "mixed_palindrome_instances_checked": len(mixed_samples), "mixed_samples": mixed_samples,
              "base1286_shell_families": base1286_shell_checks(rows),
              "scope": "Two infinite core lifts in each accepting base; no new accepting base or infinite set of accepting bases is inferred."}
    target = ROOT / "results/universal_core_lifts.json"
    target.write_text(json.dumps(report, indent=2) + "\n")
    print(json.dumps({"status": report["status"], "formal_identities": 8,
                      "source_path_count": len(rows), "lifted_core_instances_checked": len(samples),
                      "mixed_palindrome_instances_checked": len(mixed_samples),
                      "word_coefficient_checks": coefficient_checks,
                      "full_shell_transitions_checked": report["base1286_shell_families"]["integer_and_independent_digit_array_transitions_checked"]}))


if __name__ == "__main__":
    main()
