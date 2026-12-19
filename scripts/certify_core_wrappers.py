"""Prove run-extended two-source wrappers in a free polynomial ring."""

from collections import Counter
from hashlib import sha256
import json
from pathlib import Path
import sys

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))
from lychrelf.core_wrappers import shift_core_chain, wrap_core_chains
from certify_universal_core_insertions import audit_chain, insertion_words


class Poly(dict):
    VARIABLES = ("b", "B", "Q", "u", "w", "rw", "z", "rz", "f", "rf", "y", "ry",
                 "v", "rv", "d", "rd", "e", "re", "h", "rh")
    ZERO = (0,)*20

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
        out = Counter(self)
        for powers, coefficient in other.items():
            out[powers] += coefficient
        return Poly({p: c for p, c in out.items() if c})

    __radd__ = __add__

    def __neg__(self):
        return Poly({p: -c for p, c in self.items()})

    def __sub__(self, other):
        return self+(-other)

    def __rsub__(self, other):
        return -self+other

    def __mul__(self, other):
        other = self.scalar(other) if isinstance(other, int) else other
        out = Counter()
        for left, a in self.items():
            for right, b in other.items():
                out[tuple(x+y for x, y in zip(left, right))] += a*b
        return Poly({p: c for p, c in out.items() if c})

    __rmul__ = __mul__

    def __pow__(self, exponent):
        result = self.scalar(1)
        for _ in range(exponent):
            result = result*self
        return result


def formal_checks():
    b, B, Q, u, w, rw, z, rz, f, rf, y, ry, v, rv, d, rd, e, re, h, rh = [
        Poly.variable(i) for i in range(20)]

    def cat(*segments):
        value, reverse, power = Poly.scalar(0), Poly.scalar(0), Poly.scalar(1)
        for nv, nr, np in segments:
            value, reverse, power = value*np+nv, nr*power+reverse, power*np
        return value, reverse, power

    def bar(segment):
        value, reverse, power = segment
        return power-1-value, power-1-reverse, power

    def zeros(power):
        return Poly.scalar(0), Poly.scalar(0), power

    def maximums(power):
        return power-1, power-1, power

    W, Z, F, Y = (w, rw, B), (z, rz, b*B), (f, rf, b*B), (y, ry, b*b*B)
    V, D, E, H = (v, rv, Q), (d, rd, b*Q), (e, re, b*Q), (h, rh, b*b*Q)
    M, O = maximums(b), zeros(b)
    words = {
        "I": [cat(W, zeros(b*u), bar(F), M, V, O, bar(F), maximums(b*u), W),
              cat(Z, maximums(u), bar(Y), D, bar(Y), zeros(u), Z),
              cat(F, zeros(b*u), bar(W), M, E, O, bar(W), maximums(b*u), F),
              cat(Y, maximums(u), bar(Z), H, bar(Z), zeros(u), Y)],
        "II": [cat(W, zeros(b*b*u), bar(W), M, E, O, bar(W), maximums(b*b*u), W),
               cat(Z, maximums(b*u), bar(Z), H, bar(Z), zeros(b*u), Z),
               cat(F, zeros(b*u), bar(F), M, V, O, bar(F), maximums(b*u), F),
               cat(Y, maximums(u), bar(Y), D, bar(Y), zeros(u), Y)]}
    outer = [z-w-b*rw-b+1+B, f-z-rz-1, y-f-b*rf-b+1+b*B,
             y+ry+1-(b-1)*b*B-b*w]
    inner = [d-v-b*rv-b+1+Q, e-d-rd-1, h-e-b*re-b+1+b*Q,
             h+rh+1-(b-1)*b*Q-b*v]
    A = b**6*B**3*Q*u**2+1
    K = b**4*B**2*Q*u+b*B*u
    J = b**3*B**2*u
    T = b**7*B**3*Q*u**2-b**5*B**2*Q*u-b**2*B*u+1
    expected = {
        "I": [-A*outer[0]+K*outer[2]-J*inner[0],
              -A*outer[1]-K*outer[3]-J*inner[1],
              b*K*outer[0]-A*outer[2]-J*inner[2],
              b*K*outer[1]+A*outer[3]+J*inner[3]],
        "II": [-T*outer[0]-J*inner[2], -T*outer[1]+J*inner[3],
               -T*outer[2]-b*J*inner[0], T*outer[3]-b*J*inner[1]]}
    records = []
    for kind, phases in words.items():
        core_power = b**(6 if kind == "I" else 7)*B**4*Q*u**2
        for phase, (value, reverse, power) in enumerate(phases):
            assert power == core_power*b**(0 if phase == 0 else 2 if phase == 3 else 1)
            actual = value+b*reverse+b-1-power if phase % 2 == 0 else value+reverse+1
            target = phases[phase+1][0] if phase < 3 else cat(M, phases[0], O)[0]
            assert not actual-target-expected[kind][phase], (kind, phase)
            records.append({"kind": kind, "phase": phase,
                            "source_defect_identity_verified": True,
                            "fixed_width_power_verified": True})
    return {"variables": list(Poly.VARIABLES), "identities": records,
            "specializations": "B=b^ell, Q=b^m, u=b^r; ell,m>=1 and r>=0 are independent.",
            "scope": "Unrestricted polynomial identities before setting either source's four defects to zero."}


def words_digest(words):
    return sha256(json.dumps(words, separators=(",", ":")).encode()).hexdigest()


def main():
    source = ROOT/"results/run_core_lifts.json"
    data = json.loads(source.read_text())
    chains = data["source_chains"]
    for path, digest in data["sources_sha256"].items():
        assert sha256((ROOT/path).read_bytes()).hexdigest() == digest
    formal = formal_checks()
    specializations = 0
    for row in chains:
        base, chain = row["base"], row["chain"]
        audit_chain(chain, base)
        shifted = shift_core_chain(chain, base)
        audit_chain(shifted, base)
        for kind in ("I", "II"):
            inner = shifted if kind == "I" else chain
            wrapped = wrap_core_chains(chain, inner, base, kind)
            assert list(map(tuple, wrapped)) == insertion_words(chain, base, kind)
            specializations += 1
    records, pair_counts = [], Counter()
    for i, outer in enumerate(chains):
        for j, inner in enumerate(chains):
            base = outer["base"]
            if inner["base"] != base:
                continue
            pair_counts[base] += 1
            for kind in ("I", "II"):
                for extension in (0, 1, 3):
                    words = wrap_core_chains(outer["chain"], inner["chain"], base, kind, extension)
                    audit_chain(words, base)
                    width = 4*len(outer["chain"][0])+len(inner["chain"][0])+6+(kind == "II")+2*extension
                    assert len(words[0]) == width
                    records.append({"outer_index": i, "inner_index": j, "base": base,
                                    "kind": kind, "extension": extension, "core_width": width,
                                    "phase_words_sha256": words_digest(words)})
    report = {"status": "universal_two_source_run_wrappers_certified",
              "proof_document": "docs/universal-core-wrappers.md", "novelty_claimed": False,
              "sources_sha256": {str(p.relative_to(ROOT)): sha256(p.read_bytes()).hexdigest()
                  for p in (source, Path(__file__), ROOT/"lychrelf/core_wrappers.py",
                            ROOT/"scripts/certify_universal_core_insertions.py")},
              "formal_algebra": formal, "source_chains": len(chains),
              "same_base_ordered_pairs": sum(pair_counts.values()), "pair_counts_by_base": dict(pair_counts),
              "old_insertion_specializations_checked": specializations,
              "raw_shift_chains_checked": len(chains), "extensions_audited": [0, 1, 3],
              "constructed_chains": len(records), "integer_phase_transitions_checked": 4*len(records),
              "records": records,
              "limits": ["Only valid same-base source chains are used.",
                         "No new accepting base or ordinary numerical-orbit separation is asserted.",
                         "Completeness for particular grammars requires a separate language theorem."]}
    (ROOT/"results/core_wrappers.json").write_text(json.dumps(report, indent=2)+"\n")
    print(json.dumps({k: report[k] for k in ("source_chains", "same_base_ordered_pairs",
                                           "constructed_chains", "integer_phase_transitions_checked")}))


if __name__ == "__main__":
    main()
