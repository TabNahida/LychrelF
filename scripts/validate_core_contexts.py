"""Independent coefficient and column audit of saved fixed-context proofs.

This does not import the context library or its certificate generator.
The saved phase pairs must satisfy all four equations at fixed width.
"""

from collections import Counter
from hashlib import sha256
import json
from pathlib import Path

from validate_universal_core_insertions import core_column_operation

ROOT = Path(__file__).resolve().parents[1]


def value(word, base):
    return sum(d * base ** i for i, d in enumerate(reversed(word)))


def check_context(base, left, right, pairs):
    """Check the certificate as four coefficient equations, not updates."""
    k = len(left) + 1
    assert len(right) == k - 1 and len(pairs) == 5
    assert isinstance(base, int) and not isinstance(base, bool) and base >= 2
    for A, B in pairs:
        assert len(A) == len(B) == k
        assert all(isinstance(d, int) and not isinstance(d, bool)
                   and 0 <= d < base for word in (A, B) for d in word)
    assert pairs[0] == [list(left) + [base - 1], [0] + list(right)]
    assert pairs[-1] == [[base - 1] + list(left), list(right) + [0]]
    for phase in range(4):
        A, B = pairs[phase]
        C, D = pairs[phase + 1]
        a, c, ar, cr = value(A, base), value(B, base), value(A[::-1], base), value(B[::-1], base)
        aa, cc = value(C, base), value(D, base)
        if phase % 2 == 0:
            assert a + base*cr + 1 - base**k - base*aa == 0
            assert c + base*ar + base - 1 - (base - 1)*base**k - cc == 0
        else:
            assert a + cr - aa == 0
            assert c + ar + 1 - base**k - cc == 0


def audit_chain(words, base):
    n = len(words[0])
    assert n >= 1 and list(map(len, words)) == [n, n + 1, n + 1, n + 2]
    for phase in range(4):
        target = words[phase + 1] if phase < 3 else [base - 1] + words[0] + [0]
        assert core_column_operation(words[phase], base, phase % 2 == 0) == target


def shifted(chain, base):
    G = core_column_operation(chain[3], base, False)
    H = core_column_operation(G, base, True)
    result = [chain[2], chain[3], G, H]
    audit_chain(result, base)
    return result


def application(pairs, chain):
    return [A + word + B for (A, B), word in zip(pairs, chain)]


def digest(words):
    return sha256(json.dumps(words, separators=(",", ":")).encode()).hexdigest()


def candidate_wrapper(row, kind, extension):
    base, chain = row["base"], row["chain"]
    W, F = chain[0], chain[2]
    middle = F if kind == "I" else W
    count = extension + (1 if kind == "I" else 2)
    complement = [base - 1 - d for d in middle]
    return W + [0]*count + complement, complement + [base - 1]*count + W


def rejected_update(base, left, right):
    """Independent divmod extraction only for rejected-candidate controls."""
    width = len(left) + 1
    A, B = left + [base - 1], [0] + right
    for phase in range(4):
        a, c = value(A, base), value(B, base)
        ar, cr = value(A[::-1], base), value(B[::-1], base)
        if phase % 2 == 0:
            numerator = a + base*cr + 1 - base**width
            if numerator % base:
                return "raw context update is not integral"
            a, c = numerator // base, c + base*ar + base - 1 - (base - 1)*base**width
        else:
            a, c = a + cr, c + ar + 1 - base**width
        if not (0 <= a < base**width and 0 <= c < base**width):
            return "context update exceeds its fixed width"
        A = [a // base**i % base for i in reversed(range(width))]
        B = [c // base**i % base for i in reversed(range(width))]
    if (A, B) != ([base - 1] + left, right + [0]):
        return "context does not close after four half-steps"
    return None


def main():
    certificate = ROOT / "results/core_contexts.json"
    data = json.loads(certificate.read_text())
    for path, expected in data["sources_sha256"].items():
        assert sha256((ROOT / path).read_bytes()).hexdigest() == expected
    rows = json.loads((ROOT / "results/run_core_lifts.json").read_text())["source_chains"]
    contexts = data["contexts"]
    expected_applications, candidates = set(), set()
    counts = Counter()
    for i, context in enumerate(contexts):
        assert context["index"] == i
        base = context["base"]
        left, right = context["left"], context["right"]
        assert context["half_width"] == len(left) + 1
        check_context(base, left, right, context["phase_pairs"])
        counts[context["kind"]] += 1
        if context["kind"].startswith("wrapper_"):
            kind = "I" if context["kind"] == "wrapper_I" else "II"
            outer, extension = context["outer_source_index"], context["extension"]
            assert base == rows[outer]["base"]
            assert (left, right) == candidate_wrapper(rows[outer], kind, extension)
            assert context["inner_phase"] == int(kind == "II")
            assert (outer, kind, extension) not in candidates
            candidates.add((outer, kind, extension))
        elif context["kind"] == "padding":
            assert not left and not right
        else:
            assert context["kind"] == "base146_additional_branch" and base == 146
            assert left == [36, 82, 112, 49, 55, 72]
            assert right == [72, 55, 50, 111, 81, 37]
            assert data["base146_additional_context_index"] == i
        for j, row in enumerate(rows):
            if row["base"] == base:
                expected_applications.add((i, j, context.get("inner_phase", 0)))
    observed_applications = set()
    for record in data["applications"]:
        i, j, phase = (record[k] for k in ("context_index", "source_index", "source_phase"))
        assert (i, j, phase) not in observed_applications
        observed_applications.add((i, j, phase))
        context, row = contexts[i], rows[j]
        base = row["base"]
        source = shifted(row["chain"], base) if phase else row["chain"]
        audit_chain(source, base)
        words = application(context["phase_pairs"], source)
        assert record["width"] == len(words[0])
        assert record["phase_words_sha256"] == digest(words)
        audit_chain(words, base)
    assert observed_applications == expected_applications
    for record in data["rejected_wrapper_II_contexts"]:
        outer, extension = record["outer_source_index"], record["extension"]
        assert (outer, "II", extension) not in candidates
        candidates.add((outer, "II", extension))
        assert record["base"] == rows[outer]["base"]
        left, right = candidate_wrapper(rows[outer], "II", extension)
        assert rejected_update(record["base"], left, right) == record["reason"]
    assert candidates == {(i, kind, extension) for i in range(len(rows))
                          for kind in ("I", "II") for extension in (0, 1, 3)}
    special = contexts[data["base146_additional_context_index"]]
    compositions = set()
    for record in data["compositions"]:
        i, kind = record["source_index"], record["kind"]
        assert (i, kind) not in compositions and rows[i]["base"] == 146
        compositions.add((i, kind))
        wrapper = next(c for c in contexts if c["kind"] == "wrapper_I"
                       and c["outer_source_index"] == i and c["extension"] == 1)
        pad = next(c for c in contexts if c["base"] == 146 and c["kind"] == "padding")
        outer, inner = {"K_after_wrapper": (special, wrapper), "wrapper_after_K": (wrapper, special),
                        "K_after_padding": (special, pad), "padding_after_K": (pad, special),
                        "K_after_K": (special, special)}[kind]
        left = outer["left"] + [145] + inner["left"]
        right = inner["right"] + [0] + outer["right"]
        assert (record["left"], record["right"]) == (left, right)
        pairs = record["phase_pairs"]
        check_context(146, left, right, pairs)
        assert pairs == [[A + C, D + B] for (A, B), (C, D)
                         in zip(outer["phase_pairs"], inner["phase_pairs"])]
        words = application(pairs, rows[i]["chain"])
        assert words == application(outer["phase_pairs"], application(inner["phase_pairs"], rows[i]["chain"]))
        assert record["phase_words_sha256"] == digest(words)
        audit_chain(words, 146)
    assert compositions == {(i, kind) for i, row in enumerate(rows) if row["base"] == 146
                            for kind in ("K_after_wrapper", "wrapper_after_K", "K_after_padding", "padding_after_K", "K_after_K")}
    assert counts == {"padding": 13, "wrapper_I": 213, "wrapper_II": 150, "base146_additional_branch": 1}
    assert data["counts"] == {"contexts": len(contexts), "applications": len(observed_applications),
                             "composition_applications": len(compositions), "rejected_wrapper_II_contexts": 63,
                             "integer_transitions": 4*(len(observed_applications) + len(compositions))}
    sources = ("results/core_contexts.json", "results/run_core_lifts.json",
               "scripts/validate_core_contexts.py", "scripts/validate_universal_core_insertions.py")
    report = {"status": "independent_fixed_context_audit_passed", "counts": data["counts"],
              "context_kinds": dict(counts), "complete_requested_population_checked": True,
              "sources_sha256": {p: sha256((ROOT / p).read_bytes()).hexdigest() for p in sources}}
    (ROOT / "results/core_context_validation.json").write_text(json.dumps(report, indent=2) + "\n")
    print(json.dumps(report["counts"]))


if __name__ == "__main__":
    main()
