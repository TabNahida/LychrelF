"""Certify two universal core insertions found in the complete grammar.

All eight word identities are reduced to the original four core defects
in a free ten-variable integer polynomial ring. No base is sampled for
the theorem; the 71 saved chains separately audit actual digit words.
"""

from collections import Counter
from hashlib import sha256
import json
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]


class Poly(dict):
    VARIABLES = ("b", "B", "w", "rw", "z", "rz", "f", "rf", "y", "ry")
    ZERO = (0,)*10

    @classmethod
    def scalar(cls, value):
        return cls({cls.ZERO: value} if value else {})

    @classmethod
    def variable(cls, index):
        powers = list(cls.ZERO)
        powers[index] = 1
        return cls({tuple(powers): 1})

    def __add__(self, other):
        other = self.scalar(other) if isinstance(other, int) else other
        result = Counter(self)
        for powers, coefficient in other.items():
            result[powers] += coefficient
        return Poly({p: c for p, c in result.items() if c})

    __radd__ = __add__

    def __neg__(self):
        return Poly({p: -c for p, c in self.items()})

    def __sub__(self, other):
        return self+(-other)

    def __rsub__(self, other):
        return -self+other

    def __mul__(self, other):
        other = self.scalar(other) if isinstance(other, int) else other
        result = Counter()
        for left, a in self.items():
            for right, b in other.items():
                result[tuple(x+y for x, y in zip(left, right))] += a*b
        return Poly({p: c for p, c in result.items() if c})

    __rmul__ = __mul__

    def __pow__(self, exponent):
        result = self.scalar(1)
        for _ in range(exponent):
            result = result*self
        return result


def formal_words():
    b, B, w, rw, z, rz, f, rf, y, ry = [Poly.variable(i) for i in range(10)]

    def cat(*segments):
        v, r, power = Poly.scalar(0), Poly.scalar(0), Poly.scalar(1)
        for nv, nr, np in segments:
            v, r, power = v*np+nv, nr*power+r, power*np
        return v, r, power

    def bar(segment):
        v, r, power = segment
        return power-1-v, power-1-r, power

    W, Z, F, Y = (w, rw, B), (z, rz, b*B), (f, rf, b*B), (y, ry, b*b*B)
    zero, M = (Poly.scalar(0), Poly.scalar(0), b), (b-1, b-1, b)
    G, H = cat(M, W, zero), cat(zero, Z, M)
    patterns = {
        "I": [cat(W, zero, bar(F), M, F, zero, bar(F), M, W),
              cat(Z, bar(Y), Y, bar(Y), Z),
              cat(F, zero, bar(W), M, G, zero, bar(W), M, F),
              cat(Y, bar(Z), H, bar(Z), Y)],
        "II": [cat(W, zero, zero, bar(W), M, F, zero, bar(W), M, M, W),
               cat(Z, M, bar(Z), Y, bar(Z), zero, Z),
               cat(F, zero, bar(F), G, bar(F), M, F),
               cat(Y, bar(Y), Z, bar(Y), Y)]}
    defects = [z-w-b*rw-b+1+B, f-z-rz-1,
               y-f-b*rf-b+1+b*B, ry+y+1-(b-1)*b*B-b*w]
    R = b**7*B**4+1
    Hc = b**5*B**3-b**3*B**2+b*B
    D = b**7*B**4-b**5*B**3-b**2*B+1
    J = b**3*B**2
    matrices = {
        "I": [[-R, 0, Hc, 0], [0, -R, 0, -Hc],
              [b*Hc, 0, -R, 0], [0, b*Hc, 0, R]],
        "II": [[-D, 0, -J, 0], [0, -D, 0, J],
               [-b*J, 0, -D, 0], [0, -b*J, 0, D]]}
    records = []
    for kind, words in patterns.items():
        for phase, (v, r, power) in enumerate(words):
            assert power == b**(7+(phase in (1, 2))+2*(phase == 3))*B**5
            actual = v+b*r+b-1-power if phase % 2 == 0 else v+r+1
            target = words[phase+1][0] if phase < 3 else cat(M, words[0], zero)[0]
            reduction = sum((factor*defect for factor, defect in zip(matrices[kind][phase], defects)), Poly.scalar(0))
            assert not actual-target-reduction, (kind, phase)
            records.append({"insertion": kind, "phase": phase,
                            "residual_identity_verified": True,
                            "nonzero_source_defect_coefficients": sum(bool(c) for c in matrices[kind][phase])})
    return {"free_variables": list(Poly.VARIABLES), "word_residual_identities": records,
            "method": "Exact segment values, fixed-width reversal, and powers; compare residual to the displayed linear combination of four source defects."}


def insertion_words(chain, base, kind):
    W, Z, F, Y = map(tuple, chain)
    M, zero = (base-1,), (0,)
    bar = lambda word: tuple(base-1-d for d in word)
    G, H = M+W+zero, zero+Z+M
    if kind == "I":
        return [W+zero+bar(F)+M+F+zero+bar(F)+M+W,
                Z+bar(Y)+Y+bar(Y)+Z,
                F+zero+bar(W)+M+G+zero+bar(W)+M+F,
                Y+bar(Z)+H+bar(Z)+Y]
    assert kind == "II"
    return [W+zero+zero+bar(W)+M+F+zero+bar(W)+M+M+W,
            Z+M+bar(Z)+Y+bar(Z)+zero+Z,
            F+zero+bar(F)+G+bar(F)+M+F,
            Y+bar(Y)+Z+bar(Y)+Y]


def integer(word, base):
    result = 0
    for digit in word:
        result = result*base+digit
    return result


def audit_chain(words, base):
    n = len(words[0])
    assert list(map(len, words)) == [n, n+1, n+1, n+2]
    for phase, word in enumerate(words):
        assert all(0 <= d < base for d in word)
        v, r = integer(word, base), integer(word[::-1], base)
        actual = v+base*r+base-1-base**len(word) if phase % 2 == 0 else v+r+1
        target = words[phase+1] if phase < 3 else (base-1,)+tuple(words[0])+(0,)
        assert 0 <= actual < base**len(target)
        assert actual == integer(target, base)


def main():
    source = ROOT/"results/run_core_lifts.json"
    inputs = json.loads(source.read_text())
    for path, digest in inputs["sources_sha256"].items():
        assert sha256((ROOT/path).read_bytes()).hexdigest() == digest
    formal = formal_words()
    records = []
    for index, record in enumerate(inputs["source_chains"]):
        base, chain = record["base"], record["chain"]
        audit_chain(chain, base)
        for kind in ("I", "II"):
            words = insertion_words(chain, base, kind)
            assert len(words[0]) == 5*len(chain[0])+7
            audit_chain(words, base)
            records.append({"source_index": index, "base": base, "insertion": kind,
                            "source_width": len(chain[0]), "inserted_width": len(words[0]),
                            "phase_words_most_first": words})
    report = {"status": "two_universal_core_insertions_certified",
              "proof_document": "docs/universal-core-insertions.md", "novelty_claimed": False,
              "sources_sha256": {str(p.relative_to(ROOT)): sha256(p.read_bytes()).hexdigest()
                                 for p in (source, Path(__file__))},
              "source_chains": len(inputs["source_chains"]), "source_bases": inputs["source_bases"],
              "formal_algebra": formal, "records": records,
              "integer_phase_transitions_checked": 4*len(records),
              "scope": "Every valid fixed-width source chain in every integer base >=2; both output widths are 5*ell+7.",
              "limitations": ["No new accepting base follows from a preserving construction.",
                              "No converse, unique parameter encoding, complete closure language, or distinct-orbit claim is made."]}
    (ROOT/"results/universal_core_insertions.json").write_text(json.dumps(report, indent=2)+"\n")
    print(json.dumps({"source_chains": len(inputs["source_chains"]), "bases": len(inputs["source_bases"]),
                      "constructed_chains": len(records), "integer_phase_transitions": 4*len(records),
                      "formal_residual_identities": 8}))


if __name__ == "__main__":
    main()
