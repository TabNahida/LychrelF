"""Certify fixed contexts, their composition, and wrapper specializations."""

from hashlib import sha256
import json
from pathlib import Path
import sys

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))
from lychrelf.core_contexts import BASE146_LEFT, BASE146_RIGHT, CoreContext, validate_core_chain
from lychrelf.core_wrappers import shift_core_chain, wrap_core_chains
from certify_core_wrappers import Poly


def formal_checks():
    """Compare unrestricted polynomial coefficients of both half-steps."""
    b, p, q, a, ar, c, cr, x, xr, aa, cc = [Poly.variable(i) for i in range(11)]
    value, reverse = a*q*p + p*x + c, cr*q*p + p*xr + ar
    raw_inner = x + b*xr + b - 1 - q
    raw_actual = value + b*reverse + b - 1 - p*p*q
    raw_target = aa*b*q*p + p*raw_inner + cc
    raw_defect = (a + b*cr + 1 - p - b*aa)*p*q + c + b*ar + b - 1 - (b - 1)*p - cc
    assert not raw_actual - raw_target - raw_defect
    sum_inner = x + xr + 1
    sum_target = aa*q*p + p*sum_inner + cc
    sum_defect = (a + cr - aa)*p*q + c + ar + 1 - p - cc
    assert not value + reverse + 1 - sum_target - sum_defect
    return {"free_variables": ["b", "p", "q", "a", "a_star", "c", "c_star", "x", "x_star", "a_next", "c_next"],
            "unrestricted_polynomial_identities": 2,
            "specialization": "p=b^k and q=b^n, with k,n independent positive integers"}


def digest(words):
    return sha256(json.dumps(words, separators=(",", ":")).encode()).hexdigest()


def formal_wrapper_I_checks():
    """Prove the specialization after substituting all source equations."""
    b, B, u, w, rw, rz, rf = [Poly.variable(i) for i in range(7)]
    z = w + b*rw + b - 1 - B
    f = z + rz + 1
    y = f + b*rf + b - 1 - b*B
    ry = (b - 1)*b*B + b*w - y - 1

    def cat(*parts):
        v, r, power = Poly.scalar(0), Poly.scalar(0), Poly.scalar(1)
        for nv, nr, np in parts:
            v, r, power = v*np + nv, nr*power + r, power*np
        return v, r, power

    def bar(part):
        v, r, power = part
        return power - 1 - v, power - 1 - r, power

    W, Z, F, Y = (w, rw, B), (z, rz, b*B), (f, rf, b*B), (y, ry, b*b*B)
    O, M = (0, 0, b), (b - 1, b - 1, b)
    Or, Mr = (0, 0, u), (u - 1, u - 1, u)
    L, R = cat(W, O, Or, bar(F)), cat(bar(F), M, Mr, W)
    pairs = [(cat(L, M), cat(O, R)),
             (cat(Z, Mr, bar(Y)), cat(bar(Y), Or, Z)),
             (cat(F, O, Or, bar(W), M), cat(O, bar(W), M, Mr, F)),
             (cat(Y, Mr, bar(Z)), cat(bar(Z), Or, Y)),
             (cat(M, L), cat(R, O))]
    p = b**3 * B**2 * u
    for phase in range(4):
        (a, ar, ap), (c, cr, cp) = pairs[phase]
        (aa, _, aap), (cc, _, ccp) = pairs[phase + 1]
        assert ap == cp == aap == ccp == p
        if phase % 2 == 0:
            assert not a + b*cr + 1 - p - b*aa
            assert not c + b*ar + b - 1 - (b - 1)*p - cc
        else:
            assert not a + cr - aa
            assert not c + ar + 1 - p - cc
    return {"coefficient_identities": 8,
            "free_variables": ["b", "B", "u", "w", "w_star", "z_star", "f_star"],
            "specialization": "B=b^ell, u=b^r, ell>=1, r>=0; all outer source equations substituted"}


def wrapper_context(chain, base, kind, extension):
    W, _, F, _ = map(tuple, chain)
    complement = lambda word: tuple(base - 1 - d for d in word)
    middle = F if kind == "I" else W
    count = extension + (1 if kind == "I" else 2)
    return CoreContext(base, W + (0,)*count + complement(middle),
                       complement(middle) + (base - 1,)*count + W)


def main():
    source = ROOT / "results/run_core_lifts.json"
    data = json.loads(source.read_text())
    for path, expected in data["sources_sha256"].items():
        assert sha256((ROOT / path).read_bytes()).hexdigest() == expected
    chains = data["source_chains"]
    contexts, applications, rejected = [], [], []

    def add(context, description, inputs):
        index = len(contexts)
        contexts.append({"index": index, "base": context.base, "left": context.left,
                         "right": context.right, "half_width": context.half_width,
                         "phase_pairs": context.phase_pairs, **description})
        for source_index, chain in inputs:
            words = context.apply(chain)
            validate_core_chain(words, context.base)
            applications.append({"context_index": index, "source_index": source_index,
                                 "source_phase": description.get("inner_phase", 0),
                                 "width": len(words[0]), "phase_words_sha256": digest(words)})
        return index

    for base in sorted({row["base"] for row in chains}):
        add(CoreContext(base, (), ()), {"kind": "padding"},
            [(i, row["chain"]) for i, row in enumerate(chains) if row["base"] == base])
    for i, row in enumerate(chains):
        base, chain = row["base"], row["chain"]
        for kind in ("I", "II"):
            for extension in (0, 1, 3):
                try:
                    context = wrapper_context(chain, base, kind, extension)
                except ValueError as error:
                    assert kind == "II"
                    rejected.append({"outer_source_index": i, "base": base,
                                     "extension": extension, "reason": str(error)})
                    continue
                inputs = []
                for j, inner in enumerate(chains):
                    if inner["base"] != base:
                        continue
                    supplied = inner["chain"] if kind == "I" else shift_core_chain(inner["chain"], base)
                    assert context.apply(supplied) == tuple(map(tuple, wrap_core_chains(chain, inner["chain"], base, kind, extension)))
                    inputs.append((j, supplied))
                add(context, {"kind": "wrapper_" + kind, "outer_source_index": i,
                              "extension": extension, "inner_phase": int(kind == "II")}, inputs)

    special = CoreContext(146, BASE146_LEFT, BASE146_RIGHT)
    index = add(special, {"kind": "base146_additional_branch"},
                [(i, row["chain"]) for i, row in enumerate(chains) if row["base"] == 146])
    compositions = []
    for i, row in enumerate(chains):
        if row["base"] != 146:
            continue
        chain = row["chain"]
        other = wrapper_context(chain, 146, "I", 1)
        pad = CoreContext(146, (), ())
        for label, outer, inner in (("K_after_wrapper", special, other),
                                    ("wrapper_after_K", other, special),
                                    ("K_after_padding", special, pad),
                                    ("padding_after_K", pad, special),
                                    ("K_after_K", special, special)):
            composed = outer.compose(inner)
            for phase, (A, B) in enumerate(composed.phase_pairs):
                assert A == outer.phase_pairs[phase][0] + inner.phase_pairs[phase][0]
                assert B == inner.phase_pairs[phase][1] + outer.phase_pairs[phase][1]
            words = composed.apply(chain)
            assert words == outer.apply(inner.apply(chain))
            validate_core_chain(words, 146)
            compositions.append({"source_index": i, "kind": label,
                                 "left": composed.left, "right": composed.right,
                                 "phase_pairs": composed.phase_pairs, "phase_words_sha256": digest(words)})
        assert special.compose(other).compose(pad) == special.compose(other.compose(pad))
    sources = ("results/run_core_lifts.json", "lychrelf/core_contexts.py", "lychrelf/core_wrappers.py",
               "scripts/certify_core_contexts.py", "scripts/certify_core_wrappers.py")
    report = {"status": "fixed_context_theorem_and_certificates_verified", "novelty_claimed": False,
              "proof_document": "docs/fixed-core-contexts.md", "formal_checks": formal_checks(),
              "wrapper_I_formal_checks": formal_wrapper_I_checks(),
              "sources_sha256": {p: sha256((ROOT / p).read_bytes()).hexdigest() for p in sources},
              "contexts": contexts, "applications": applications, "compositions": compositions,
              "rejected_wrapper_II_contexts": rejected,
              "base146_additional_context_index": index,
              "counts": {"contexts": len(contexts), "applications": len(applications),
                         "composition_applications": len(compositions),
                         "integer_transitions": 4*(len(applications) + len(compositions)),
                         "rejected_wrapper_II_contexts": len(rejected)},
              "scope": "Each finite certificate preserves every valid same-base returning source chain, at every source width. The saved applications are arithmetic controls, not the universal proof.",
              "limits": ["No complete classification of contexts is asserted.",
                         "Wrapper I fits this certificate for every valid outer chain. Wrapper II does not always fit; rejected fixed contexts do not refute the separate wrapper theorem.",
                         "Padding is a nonidentity semigroup element.",
                         "Returning internal cores require a separate compatible shell to prove ordinary Lychrel behavior."]}
    (ROOT / "results/core_contexts.json").write_text(json.dumps(report, indent=2) + "\n")
    print(json.dumps(report["counts"]))


if __name__ == "__main__":
    main()
