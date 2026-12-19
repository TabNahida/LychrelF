"""Independent token-word and substituted-polynomial wrapper audit.

No wrapper constructor or generator polynomial code is imported. The
formal source equations are substituted first in twelve free variables.
"""

from collections import defaultdict
from hashlib import sha256
import json
from pathlib import Path

from validate_universal_core_insertions import core_column_operation

ROOT = Path(__file__).resolve().parents[1]
PATTERNS = {
    "I": ["W Or O !F M V O !F Mr M W", "Z Mr !Y D !Y Or Z",
          "F Or O !W M E O !W Mr M F", "Y Mr !Z H !Z Or Y"],
    "II": ["W Or O O !W M E O !W Mr M M W", "Z Mr M !Z H !Z Or O Z",
           "F Or O !F M V O !F Mr M F", "Y Mr !Y D !Y Or Y"]}


class Encoded:
    def __init__(self, terms, degree=(0,)*12):
        assert all(0 <= d < 16 for d in degree)
        self.terms = {e: c for e, c in terms.items() if c}
        self.degree = degree

    @classmethod
    def variable(cls, index):
        degree = [0]*12
        degree[index] = 1
        return cls({16**index: 1}, tuple(degree))

    def __add__(self, other):
        other = other if isinstance(other, Encoded) else Encoded({0: other})
        out = defaultdict(int, self.terms)
        for e, c in other.terms.items():
            out[e] += c
        return Encoded(out, tuple(max(a, b) for a, b in zip(self.degree, other.degree)))

    __radd__ = __add__

    def __neg__(self):
        return Encoded({e: -c for e, c in self.terms.items()}, self.degree)

    def __sub__(self, other):
        return self+(-other)

    def __rsub__(self, other):
        return -self+other

    def __mul__(self, other):
        other = other if isinstance(other, Encoded) else Encoded({0: other})
        out = defaultdict(int)
        for e, a in self.terms.items():
            for f, b in other.terms.items():
                out[e+f] += a*b
        return Encoded(out, tuple(a+b for a, b in zip(self.degree, other.degree)))

    __rmul__ = __mul__

    def __pow__(self, exponent):
        result = Encoded({0: 1})
        for _ in range(exponent):
            result = result*self
        return result


def formal_audit():
    b, B, Q, u, w, rw, rz, rf, v, rv, rd, re = [Encoded.variable(i) for i in range(12)]
    z = w+b*rw+b-1-B
    f = z+rz+1
    y = f+b*rf+b-1-b*B
    ry = (b-1)*b*B+b*w-y-1
    d = v+b*rv+b-1-Q
    e = d+rd+1
    h = e+b*re+b-1-b*Q
    rh = (b-1)*b*Q+b*v-h-1
    symbols = dict(zip(("W", "Z", "F", "Y", "V", "D", "E", "H"),
        ((w, rw, B), (z, rz, b*B), (f, rf, b*B), (y, ry, b*b*B),
         (v, rv, Q), (d, rd, b*Q), (e, re, b*Q), (h, rh, b*b*Q))))
    symbols.update(O=(0, 0, b), M=(b-1, b-1, b), Or=(0, 0, u), Mr=(u-1, u-1, u))

    def parse(pattern):
        segments = []
        for token in pattern.split():
            complement = token.startswith("!")
            value, reverse, power = symbols[token.lstrip("!")]
            if complement:
                value, reverse = power-1-value, power-1-reverse
            segments.append((value, reverse, power))
        value, reverse, power = Encoded({}), Encoded({}), Encoded({0: 1})
        for nv, _, np in segments:
            value = value*np+nv
            power = power*np
        for _, nr, np in reversed(segments):
            reverse = reverse*np+nr
        return value, reverse, power

    degrees, records = [0]*12, []
    for kind in ("I", "II"):
        words = [parse(p) for p in PATTERNS[kind]]
        for phase, (value, reverse, power) in enumerate(words):
            expected_power = b**((6 if kind == "I" else 7)+(0 if phase == 0 else 2 if phase == 3 else 1))*B**4*Q*u**2
            assert not (power-expected_power).terms
            actual = value+b*reverse+b-1-power if phase % 2 == 0 else value+reverse+1
            target = words[phase+1][0] if phase < 3 else (b-1)*b*words[0][2]+b*words[0][0]
            residual = actual-target
            assert not residual.terms, (kind, phase)
            degrees = [max(a, c) for a, c in zip(degrees, residual.degree)]
            records.append({"kind": kind, "phase": phase, "residual_zero": True})
    return {"free_variables": ["b", "B", "Q", "u", "w", "rw", "rz", "rf", "v", "rv", "rd", "re"],
            "identities": records, "radix": 16, "maximum_tracked_degrees": degrees,
            "method": "Substitute both source chains, parse independent literal token templates, reverse the segment order, and compare exact univariate-encoded polynomials."}


def literal_words(outer, inner, base, kind, extension):
    symbols = dict(zip(("W", "Z", "F", "Y", "V", "D", "E", "H"), outer+inner))
    symbols.update(O=[0], M=[base-1], Or=[0]*extension, Mr=[base-1]*extension)
    result = []
    for pattern in PATTERNS[kind]:
        word = []
        for token in pattern.split():
            block = symbols[token.lstrip("!")]
            word += [base-1-d for d in block] if token.startswith("!") else list(block)
        result.append(word)
    return result


def audit_columns(words, base):
    for phase, word in enumerate(words):
        target = words[phase+1] if phase < 3 else [base-1]+words[0]+[0]
        assert core_column_operation(word, base, phase % 2 == 0) == target


def main():
    certificate = ROOT/"results/core_wrappers.json"
    data = json.loads(certificate.read_text())
    for path, digest in data["sources_sha256"].items():
        assert sha256((ROOT/path).read_bytes()).hexdigest() == digest
    source = ROOT/"results/run_core_lifts.json"
    chains = json.loads(source.read_text())["source_chains"]
    for row in chains:
        audit_columns(row["chain"], row["base"])
    formal = formal_audit()
    keys = set()
    total_digits = 0
    for record in data["records"]:
        i, j, kind, extension = (record[k] for k in ("outer_index", "inner_index", "kind", "extension"))
        assert (i, j, kind, extension) not in keys
        keys.add((i, j, kind, extension))
        outer, inner = chains[i], chains[j]
        base = record["base"]
        assert base == outer["base"] == inner["base"]
        words = literal_words(outer["chain"], inner["chain"], base, kind, extension)
        n = 4*len(outer["chain"][0])+len(inner["chain"][0])+6+(kind == "II")+2*extension
        assert record["core_width"] == n and list(map(len, words)) == [n, n+1, n+1, n+2]
        assert all(0 <= d < base for word in words for d in word)
        assert sha256(json.dumps(words, separators=(",", ":")).encode()).hexdigest() == record["phase_words_sha256"]
        audit_columns(words, base)
        total_digits += sum(map(len, words))
    expected = {(i, j, kind, extension) for i, outer in enumerate(chains)
                for j, inner in enumerate(chains) if outer["base"] == inner["base"]
                for kind in ("I", "II") for extension in (0, 1, 3)}
    assert keys == expected and len(keys) == data["constructed_chains"]
    report = {"status": "independent_two_source_wrapper_audit_passed",
              "formal_algebra": formal, "constructed_chains_checked": len(keys),
              "column_transitions_checked": 4*len(keys), "constructed_digits_checked": total_digits,
              "source_chain_column_transitions_checked": 4*len(chains),
              "complete_requested_pair_and_extension_population_checked": True,
              "sources_sha256": {str(p.relative_to(ROOT)): sha256(p.read_bytes()).hexdigest()
                  for p in (certificate, source, Path(__file__), ROOT/"scripts/validate_universal_core_insertions.py")}}
    (ROOT/"results/core_wrapper_validation.json").write_text(json.dumps(report, indent=2)+"\n")
    print(json.dumps({k: report[k] for k in ("constructed_chains_checked", "column_transitions_checked", "constructed_digits_checked")}))


if __name__ == "__main__":
    main()
