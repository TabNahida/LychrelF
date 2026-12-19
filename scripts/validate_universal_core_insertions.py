"""Independent expanded-table and column-carry audit of core insertions.

No constructor or polynomial code from the certificate generator is
imported. Sparse univariate encoding gives a second exact algebra check.
"""

from collections import defaultdict
from hashlib import sha256
import json
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]


class Encoded:
    def __init__(self, terms, degree=(0,)*10):
        assert all(0 <= d < 16 for d in degree)
        self.terms = {e: c for e, c in terms.items() if c}
        self.degree = degree

    @classmethod
    def variable(cls, index):
        degree = [0]*10
        degree[index] = 1
        return cls({16**index: 1}, tuple(degree))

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
        return self+(-other)

    def __rsub__(self, other):
        return -self+other

    def __mul__(self, other):
        other = other if isinstance(other, Encoded) else Encoded({0: other})
        terms = defaultdict(int)
        for e, a in self.terms.items():
            for f, b in other.terms.items():
                terms[e+f] += a*b
        return Encoded(terms, tuple(a+b for a, b in zip(self.degree, other.degree)))

    __rmul__ = __mul__

    def __pow__(self, exponent):
        result = Encoded({0: 1})
        for _ in range(exponent):
            result = result*self
        return result


def explicit_tables(b, B, w, rw, z, rz, f, rf, y, ry, kind):
    K = b**7*B**4
    if kind == "I":
        R = K+1
        H = b**5*B**3-b**3*B**2+b*B
        C = b**6*B**4-b**4*B**3+b**2*B**2-B
        values = [R*w-H*f+C, R*z-H*y+b*C,
                  R*f-b*H*w+C-(b-1)*B, R*y-b*H*z+K-b*H]
        reverses = [R*rw-H*rf+b*C, R*rz-H*ry+b*C,
                    R*rf-b*H*rw+K-b*H, R*ry-b*H*rz+b*C-b*(b-1)*B]
    else:
        assert kind == "II"
        D = K-b**5*B**3-b**2*B+1
        J = b**3*B**2
        C0 = b**5*B**4-b**4*B**3+b**2*B**2-B
        C1 = K-b**5*B**3+J-b**2*B
        C1r = b**6*B**4-b**5*B**3+J-b*B
        C2 = b**6*B**4-b**4*B**3+J-b*B
        C3 = K-b**5*B**3+b*J-b**2*B
        values = [D*w+J*f+C0, D*z+J*y+C1,
                  D*f+b*J*w+C2, D*y+b*J*z+C3]
        reverses = [D*rw+J*rf+C1, D*rz+J*ry+C1r,
                    D*rf+b*J*rw+C3, D*ry+b*J*rz+C3]
    return values, reverses, [b**7*B**5, b**8*B**5, b**8*B**5, b**9*B**5]


def formal_audit():
    b, B, w, rw, z, rz, f, rf, y, ry = [Encoded.variable(i) for i in range(10)]
    defects = [z-w-b*rw-b+1+B, f-z-rz-1,
               y-f-b*rf-b+1+b*B, y+ry+1-(b-1)*b*B-b*w]
    R, H = b**7*B**4+1, b**5*B**3-b**3*B**2+b*B
    D, J = b**7*B**4-b**5*B**3-b**2*B+1, b**3*B**2
    matrices = {"I": [[-R, 0, H, 0], [0, -R, 0, -H], [b*H, 0, -R, 0], [0, b*H, 0, R]],
                "II": [[-D, 0, -J, 0], [0, -D, 0, J], [-b*J, 0, -D, 0], [0, -b*J, 0, D]]}
    checked, degrees = 0, [0]*10
    for kind in ("I", "II"):
        v, r, powers = explicit_tables(b, B, w, rw, z, rz, f, rf, y, ry, kind)
        for phase in range(4):
            actual = v[phase]+b*r[phase]+b-1-powers[phase] if phase % 2 == 0 else v[phase]+r[phase]+1
            target = v[phase+1] if phase < 3 else (b-1)*b*powers[0]+b*v[0]
            expected = sum((coefficient*defect for coefficient, defect in zip(matrices[kind][phase], defects)), Encoded({}))
            residual = actual-target-expected
            assert not residual.terms, (kind, phase)
            degrees = [max(a, c) for a, c in zip(degrees, residual.degree)]
            checked += 1
    return {"identities_checked": checked, "embedding_radix": 16,
            "maximum_tracked_degrees": degrees,
            "method": "Explicit value/reversal tables in a ten-variable sparse univariate embedding; all intermediate multidegrees stay below 16."}


def integer(word, base):
    return sum(d*base**i for i, d in enumerate(reversed(word)))


def core_column_operation(word, base, shifted):
    low = word[::-1]
    result, carry = [], 0 if shifted else 1
    for i in range(len(word)+int(shifted)):
        if shifted:
            total = carry+(low[i] if i < len(word) else -1)
            total += word[i-1] if i else base-1
        else:
            total = carry+low[i]+word[i]
        carry, digit = divmod(total, base)
        result.append(digit)
    assert carry == 0
    return result[::-1]


def main():
    path = ROOT/"results/universal_core_insertions.json"
    data = json.loads(path.read_text())
    for source, digest in data["sources_sha256"].items():
        assert sha256((ROOT/source).read_bytes()).hexdigest() == digest
    source = json.loads((ROOT/"results/run_core_lifts.json").read_text())
    formal = formal_audit()
    scalar_formulas = column_transitions = 0
    for record in data["records"]:
        original = source["source_chains"][record["source_index"]]
        base, chain = original["base"], original["chain"]
        assert base == record["base"]
        W, Z, F, Y = chain
        values = [integer(word, base) for word in chain]
        reverses = [integer(word[::-1], base) for word in chain]
        args = [base, base**len(W)]
        for v, r in zip(values, reverses):
            args += [v, r]
        table_values, table_reverses, table_powers = explicit_tables(*args, record["insertion"])
        words = record["phase_words_most_first"]
        width = 5*len(W)+7
        assert width == record["inserted_width"] and list(map(len, words)) == [width, width+1, width+1, width+2]
        for phase, word in enumerate(words):
            assert all(type(d) is int and 0 <= d < base for d in word)
            assert table_values[phase] == integer(word, base)
            assert table_reverses[phase] == integer(word[::-1], base)
            assert table_powers[phase] == base**len(word)
            scalar_formulas += 2
            target = words[phase+1] if phase < 3 else [base-1]+words[0]+[0]
            assert core_column_operation(word, base, phase % 2 == 0) == target
            column_transitions += 1
    report = {"status": "independent_universal_core_insertions_verified",
              "sources_sha256": {str(p.relative_to(ROOT)): sha256(p.read_bytes()).hexdigest()
                                 for p in (path, Path(__file__))},
              "formal_explicit_table_audit": formal,
              "constructed_chains_checked": len(data["records"]),
              "actual_word_value_reversal_formulas_checked": scalar_formulas,
              "independent_digit_column_transitions_checked": column_transitions,
              "scope": "Independent exact residual identities plus fixed-width column arithmetic for every archived constructed chain."}
    (ROOT/"results/universal_core_insertion_validation.json").write_text(json.dumps(report, indent=2)+"\n")
    print(json.dumps(report))


if __name__ == "__main__":
    main()
