"""Record the symbolic zero-buffer theorem and bounded arithmetic controls."""

from hashlib import sha256
import gzip
import json
from pathlib import Path
import sys

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))

from lychrelf.binary_zero_buffer import (
    buffer_controls, buffered_integer, family_intermediates, family_state,
    guaranteed_gap, radial_value, reverse_width, shadow_orbit,
)


def fraction_record(value):
    return [value.numerator, value.denominator]


def direct_control(width, middle_width, middle):
    value = buffered_integer(width, middle, middle_width)
    start = value
    overflows, palindrome_steps = [], []
    for step in range(2*(6+guaranteed_gap(width))):
        old_width = value.bit_length()
        value += reverse_width(value, old_width)
        overflows.append(value.bit_length()-old_width)
        if value == reverse_width(value, value.bit_length()):
            palindrome_steps.append(step+1)
    return {"buffer_width": width, "middle_width": middle_width, "middle": middle,
            "start": str(start), "overflow_word": "".join(map(str, overflows)),
            "palindrome_steps": palindrome_steps}


def invariant_failure():
    path = ROOT/"results/binary_three_cluster_product_probe.json.gz"
    data = json.loads(gzip.decompress(path.read_bytes()))
    rows = []
    for layer in data["layers"]:
        width = layer["width"]
        if width < 15:
            continue
        states = [layer["states"][index] for index in layer["retained_indices"]
                  if layer["states"][index][:2] == [0, 0]]
        violations = []
        for state in states:
            low, high = state[2:]
            radial_high = reverse_width(high, width)
            difference = (low-2*radial_high) % (1 << width)
            if difference:
                valuation = (difference & -difference).bit_length()-1
                violations.append((valuation, state, radial_high, difference))
        valuation, witness, radial_high, difference = min(violations)
        rows.append({"width": width, "phase_zero_states": len(states),
                     "exact_congruence_states": len(states)-len(violations),
                     "minimum_nonzero_valuation": valuation, "witness": witness,
                     "witness_high_radial": radial_high, "witness_difference": difference})
    return {"claim_tested": "X = 2 R_w(Y) modulo 2^w at all phase-zero states",
            "status": "refuted_on_saved_finite_recurrent_graphs",
            "scope": "This refutes this finite-graph invariant, not a statement restricted to actual infinite trajectories.",
            "rows": rows}


def build_payload():
    # A run is [bit, coefficient of r in its length, constant length].
    words = {
        "P": [[1, 0, 2], [0, 1, -4], [1, 0, 1], [0, 0, 3], [1, 1, -4], [0, 0, 1], [1, 0, 1]],
        "Q": [[1, 0, 1], [0, 0, 1], [1, 1, -4], [0, 0, 3], [1, 0, 1], [0, 1, -4], [1, 0, 2]],
        "R": [[1, 0, 2], [0, 1, -2], [1, 0, 1], [0, 0, 1], [1, 1, -3], [0, 0, 1], [1, 0, 1]],
        "S": [[1, 0, 1], [0, 0, 1], [1, 1, -3], [0, 0, 1], [1, 0, 1], [0, 1, -2], [1, 0, 2]],
    }
    # Polynomial terms [power of u, numerator, denominator], where u=2**r.
    polynomials = {
        "P": [[0, -3, 1], [1, 9, 4], [2, 3, 4]],
        "Q": [[0, 3, 1], [1, -15, 4], [2, 3, 4]],
        "R": [[0, -3, 1], [1, 3, 2], [2, 3, 2]],
        "S": [[0, 3, 1], [1, -3, 1], [2, 3, 2]],
    }
    samples = []
    for index in list(range(4, 65)) + [128, 256, 512]:
        state = family_state(index)
        intermediates = family_intermediates(index)
        samples.append({"index": index, "U": list(state),
                        "V": list(family_state(index, True)),
                        "intermediates": intermediates,
                        "radial_values": {name: fraction_record(radial_value(value))
                                          for name, value in intermediates.items()},
                        "orbit": shadow_orbit(*state, 4)})
    controls = [direct_control(*args) for args in buffer_controls()]
    return {"schema": 1,
            "scope": "An all-index formal shadow identity and a conditional finite zero-buffer barrier; no Lychrel existence or full normalized-language exclusion.",
            "shadow_prefix": shadow_orbit(6, 3, 18),
            "symbolic_words": words, "word_polynomials_in_u": polynomials,
            "family_minimum_index": 4, "family_samples": samples,
            "index_three_negative_control": shadow_orbit(42, 21, 4),
            "buffer_theorem": {"minimum_width": 16, "gap_floor": "(m-14)//2",
                               "pair_prefix": "DADADD", "forced_suffix": "A^gap_floor"},
            "direct_integer_controls": controls,
            "failed_doubled_palindrome_invariant": invariant_failure(),
            "resource_scope": {"family_indices": list(range(4, 65))+[128, 256, 512],
                               "local_coupling_widths": list(range(2, 9)),
                               "buffer_widths": [16, 17, 18, 24, 40, 80],
                               "middle_width_maximum": 10, "exhaustive_middle_width_maximum": 6,
                               "larger_middles": "0, 1, floor(2^k/3), 2^(k-1), 2^k-1",
                               "new_graph_search": False,
                               "prior_sparse_probe_status": "candidate cap before width 20; no cap increased"}}


def main():
    payload = build_payload()
    sources = ["lychrelf/binary_zero_buffer.py", "scripts/certify_binary_zero_buffer.py",
               "scripts/validate_binary_zero_buffer.py", "tests/test_binary_zero_buffer.py",
               "docs/binary-zero-buffer-barrier.md",
               "results/binary_three_cluster_product_probe.json.gz",
               "docs/binary-three-cluster-normal-form.md"]
    payload["source_sha256"] = {name: sha256((ROOT/name).read_bytes()).hexdigest() for name in sources}
    path = ROOT/"results/binary_zero_buffer_certificate.json"
    path.write_text(json.dumps(payload, indent=2)+"\n")
    print(json.dumps({"output": str(path), "family_samples": len(payload["family_samples"]),
                      "direct_integer_controls": len(payload["direct_integer_controls"])}))


if __name__ == "__main__":
    main()
