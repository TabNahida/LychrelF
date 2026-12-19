"""Independent explicit-formula and digit-array audit of run core lifts.

No constructor or formal-algebra code from the generator is imported.
Formal tables use a sparse univariate Kronecker embedding with a tracked
multidegree bound, independently of the generator's polynomial-of-polynomials.
"""

from collections import defaultdict
from hashlib import sha256
import json
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]


class Encoded:
    """Embed seven-variable integer polynomials in Z[t], without collisions."""

    def __init__(self, terms, degree=(0,)*7):
        assert all(0 <= d < 16 for d in degree)
        self.terms = {e: c for e, c in terms.items() if c}
        self.degree = degree

    @classmethod
    def variable(cls, i):
        degree = [0]*7
        degree[i] = 1
        return cls({16**i: 1}, tuple(degree))

    def __add__(self, other):
        other = other if isinstance(other, Encoded) else Encoded({0: other})
        terms = defaultdict(int, self.terms)
        for e, c in other.terms.items():
            terms[e] += c
        return Encoded(terms, tuple(max(a, b) for a, b in zip(self.degree, other.degree)))

    __radd__ = __add__

    def __neg__(self):
        return Encoded({e: -c for e, c in self.terms.items()}, self.degree)

    def __sub__(self, other):
        return self + (-other)

    def __rsub__(self, other):
        return -self + other

    def __mul__(self, other):
        other = other if isinstance(other, Encoded) else Encoded({0: other})
        terms = defaultdict(int)
        for e, a in self.terms.items():
            for f, b in other.terms.items():
                terms[e+f] += a*b
        return Encoded(terms, tuple(a+b for a, b in zip(self.degree, other.degree)))

    __rmul__ = __mul__

    def __pow__(self, n):
        result = Encoded({0: 1})
        for _ in range(n):
            result = result*self
        return result


def explicit_tables(b, B, w, rw, rz, rf, u, kind):
    z = w+b*rw+b-1-B
    f = z+rz+1
    y = f+b*rf+b-1-b*B
    ry = (b-1)*b*B+b*w-y-1
    if kind == "A":
        q = b*u
        values = [b*B**2*w*q**2 + B*(b*B-f)*q+w-B,
                  b*B**2*(z+1)*q**2-B*(y+1)*q+z,
                  b*B**2*f*q**2+b*B*(B-w)*q+f-b*B,
                  b*B**2*(y+1)*q**2-b*B*(z+1)*q+y]
        reverses = [b*B**2*(rw+1)*q**2-B*(rf+1)*q+rw,
                    b*B**2*rz*q**2+B*(b**2*B-ry)*q+rz-b*B,
                    b*B**2*(rf+1)*q**2-b*B*(rw+1)*q+rf,
                    b*B**2*ry*q**2+b*B*(b*B-rz)*q+ry-b**2*B]
        power = b*B**3*q**2
    else:
        assert kind == "B"
        q = b**2*u
        values = [B**2*w*q**2+B*(B-w)*q+w-B,
                  B**2*(z+1)*q**2-B*(z+1)*q+z,
                  B**2*f*q**2+B*(b*B-f)*q+f-b*B,
                  B**2*(y+1)*q**2-B*(y+1)*q+y]
        reverses = [B**2*(rw+1)*q**2-B*(rw+1)*q+rw,
                    B**2*rz*q**2+B*(b*B-rz)*q+rz-b*B,
                    B**2*(rf+1)*q**2-B*(rf+1)*q+rf,
                    B**2*ry*q**2+B*(b**2*B-ry)*q+ry-b**2*B]
        power = B**3*q**2
    return values, reverses, [power, b*power, b*power, b**2*power]


def formal_audit():
    b, B, w, rw, rz, rf, u = [Encoded.variable(i) for i in range(7)]
    checked, largest_bounds = 0, [0]*7
    for kind in ("A", "B"):
        v, r, powers = explicit_tables(b, B, w, rw, rz, rf, u, kind)
        for phase in range(4):
            actual = (v[phase]+b*r[phase]+b-1-powers[phase] if phase % 2 == 0
                      else v[phase]+r[phase]+1)
            expected = v[phase+1] if phase < 3 else (b-1)*b*powers[0]+b*v[0]
            residual = actual-expected
            assert not residual.terms, (kind, phase)
            largest_bounds = [max(a, c) for a, c in zip(largest_bounds, residual.degree)]
            checked += 1
    return {"table_identities_checked": checked, "embedding_radix": 16,
            "variables": ["b", "B", "w", "rw", "rz", "rf", "u"],
            "maximum_tracked_variable_degrees": largest_bounds,
            "method": "All intermediate multidegrees are below 16, making the univariate sparse embedding injective."}


def integer(word, base):
    return sum(d*base**i for i, d in enumerate(reversed(word)))


def audit_chain(chain, base):
    ell = len(chain[0])
    assert list(map(len, chain)) == [ell, ell+1, ell+1, ell+2]
    for word in chain:
        assert all(isinstance(d, int) and 0 <= d < base for d in word)
    for i, word in enumerate(chain):
        v, r = integer(word, base), integer(word[::-1], base)
        actual = v+base*r+base-1-base**len(word) if i % 2 == 0 else v+r+1
        expected_word = chain[i+1] if i < 3 else [base-1]+chain[0]+[0]
        assert actual == integer(expected_word, base)


def blocks(chain, base, kind, m):
    W, Z, F, Y = chain
    bar = lambda word: [base-1-d for d in word]
    lo = lambda n: [0]*n
    hi = lambda n: [base-1]*n
    if kind == "A":
        return [W+lo(m+1)+bar(F)+hi(m+1), Z+hi(m)+bar(Y)+lo(m),
                F+lo(m+1)+bar(W)+hi(m+1), Y+hi(m)+bar(Z)+lo(m)]
    assert kind == "B"
    return [W+lo(m+2)+bar(W)+hi(m+2), Z+hi(m+1)+bar(Z)+lo(m+1),
            F+lo(m+1)+bar(F)+hi(m+1), Y+hi(m)+bar(Y)+lo(m)]


def digit_add(word, base):
    carry, result = 0, []
    for left, right in zip(word[::-1], word):
        carry, digit = divmod(left+right+carry, base)
        result.append(digit)
    if carry:
        result.append(carry)
    return result[::-1]


def main():
    path = ROOT / "results/run_core_lifts.json"
    data = json.loads(path.read_text())
    for source, digest in data["sources_sha256"].items():
        assert sha256((ROOT/source).read_bytes()).hexdigest() == digest
    formal = formal_audit()
    sources = data["source_chains"]
    inputs = {name: json.loads((ROOT/name).read_text()) for name in {s["source"] for s in sources}}
    table_checks = 0
    for source in sources:
        chain, base = source["chain"], source["base"]
        original = inputs[source["source"]]
        if "accepting_paths" in original:
            row = original["accepting_paths"][source["index"]]
            assert base == row["base_domain"]["minimum_base"]
            assert chain[0] == row["integer_witness"]["digits_most_first"]
        else:
            row = original["records"][source["index"]]
            assert base == row["base"] and chain[0] == row["central_digits_most_first"]["W"]
        audit_chain(chain, base)
        w = integer(chain[0], base)
        rw, rz, rf = [integer(word[::-1], base) for word in chain[:3]]
        for kind in ("A", "B"):
            for m in (0, 1, 2, 7):
                lifted = [block+tail for block, tail in zip(blocks(chain, base, kind, m), chain)]
                vs, rs, ps = explicit_tables(base, base**len(chain[0]), w, rw, rz, rf, base**m, kind)
                assert vs == [integer(word, base) for word in lifted]
                assert rs == [integer(word[::-1], base) for word in lifted]
                assert ps == [base**len(word) for word in lifted]
                table_checks += 4
    for sample in data["core_samples"]:
        source = sources[sample["source_index"]]
        chain, base = source["chain"], source["base"]
        pieces = blocks(chain, base, sample["kind"], sample["extension"])
        lifted = [block*sample["repetitions"]+tail for block, tail in zip(pieces, chain)]
        assert len(lifted[0]) == sample["core_width"]
        audit_chain(lifted, base)
    for sample in data["mixed_samples"]:
        source = sources[sample["source_index"]]
        chain, base = source["chain"], source["base"]
        symbols = sample["symbols"]
        assert symbols == symbols[::-1]
        pieces = [blocks(chain, base, kind, m) for kind, m in symbols]
        lifted = [sum((piece[i] for piece in pieces), [])+word for i, word in enumerate(chain)]
        assert len(lifted[0]) == sample["core_width"]
        audit_chain(lifted, base)
    shell_source = inputs["results/discovered_shell_families.json"]
    shells = {row["base"]: row for row in shell_source["records"]}
    transitions = 0
    for sample in data["full_shell_families"]:
        base = sample["base"]
        source = next(s for s in sources if s["base"] == base)
        chain = source["chain"]
        pieces = blocks(chain, base, sample["kind"], sample["extension"])
        assert pieces == sample["phase_blocks_most_first"]
        assert len(pieces[0]) == sample["block_width"]
        row = shells[base]
        assert row["seed_k_1"]["digit_count"] == sample["base_seed_width"]
        U, V, P, Q = [row["outer_digits_most_first"][key] for key in ("U", "V", "P", "Q")]
        for n in (1, 2):
            W, Z, F, Y = [piece*n+word for piece, word in zip(pieces, chain)]
            for k in (1, 3):
                phases = [U+[base-1]*k+W+[0]*k+V,
                          P+[0]*(k-1)+Z+[base-1]*(k-1)+Q,
                          U+[base-1]*k+F+[0]*k+V,
                          P+[0]*(k-1)+Y+[base-1]*(k-1)+Q,
                          U+[base-1]*(k+1)+W+[0]*(k+1)+V]
                for before, after in zip(phases, phases[1:]):
                    assert before[0] and before[0] != before[-1]
                    assert digit_add(before, base) == after
                    transitions += 1
    assert transitions == data["integer_and_digit_array_shell_transitions_checked"]
    report = {"status": "independently_verified", "formal_explicit_table_audit": formal,
              "source": str(path.relative_to(ROOT)), "source_sha256": sha256(path.read_bytes()).hexdigest(),
              "validator_sha256": sha256(Path(__file__).read_bytes()).hexdigest(),
              "source_chains_checked": len(sources), "table_rows_checked": table_checks,
              "lifted_chains_checked": len(data["core_samples"]),
              "mixed_chains_checked": len(data["mixed_samples"]),
              "digit_array_shell_transitions_checked": transitions}
    (ROOT / "results/run_core_lift_validation.json").write_text(json.dumps(report, indent=2)+"\n")
    print(json.dumps(report))


if __name__ == "__main__":
    main()
