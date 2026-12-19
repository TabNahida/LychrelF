"""Certify all-base, all-index five-edge suffix classification.

Convex norm envelopes dispose of the positive-leading-coefficient region.
Exact packed support covers the remaining band; conic divisors, closed
modular orbits, and signed-index uniqueness finish its arithmetic reduction.
"""

from fractions import Fraction
from functools import lru_cache
from hashlib import sha256
import gzip
import json
from math import gcd, isqrt
from pathlib import Path
import sys

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))
from lychrelf.suffix_norm_envelopes import positive_norm_envelope
import certify_dyadic_four_suffixes as old

BANDS = "results/suffix_band_compression.json.gz"
OUTPUT = "results/dyadic_five_suffixes.json.gz"
MODULI = old.MODULI + (149, 151)
MIN_ANCHOR, MAX_ANCHOR = -12, 18
TRIAL_LIMIT = 100000


def compact(value):
    return json.dumps(value, separators=(",", ":"))


def prime_table(limit):
    sieve = bytearray(b"\1") * (limit+1)
    sieve[:2] = b"\0\0"
    for p in range(2, isqrt(limit)+1):
        if sieve[p]:
            sieve[p*p::p] = b"\0" * len(sieve[p*p::p])
    return tuple(i for i in range(2, limit+1) if sieve[i])


PRIMES = prime_table(TRIAL_LIMIT)


@lru_cache(None)
def positive_divisors(value):
    if value < 1 or isqrt(value) > TRIAL_LIMIT:
        raise ValueError("divisor input exceeds the declared exact factorization range")
    remaining, out = value, [1]
    for p in PRIMES:
        if p*p > remaining:
            break
        if remaining % p:
            continue
        prior, power = out[:], 1
        while remaining % p == 0:
            remaining //= p
            power *= p
            out.extend(d*power for d in prior)
    if remaining > 1:
        out.extend(d*remaining for d in out[:])
    return tuple(sorted(out))


@lru_cache(None)
def column_data(a, c, d):
    initial = tuple(pair[0] for pair in old.canonical_pairs((a, c, d, 0), 2))
    # In these finite five-edge bands the C triple is already primitive,
    # independently of e. This is checked, not assumed for other lengths.
    assert gcd(*initial) == 1
    values = {i: Fraction(value) for i, value in enumerate(initial)}
    for i in range(3, MAX_ANCHOR+1):
        values[i] = -3*values[i-1]+12*values[i-2]+64*values[i-3]
    for i in range(-1, MIN_ANCHOR-1, -1):
        values[i] = (values[i+3]+3*values[i+2]-12*values[i+1])/64
    anchors = {int(value): i for i, value in values.items() if value.denominator == 1}
    assert len(anchors) == sum(value.denominator == 1 for value in values.values())
    return initial, anchors


@lru_cache(None)
def orbit_residues(initial, modulus):
    return frozenset(row[0] for row in old.full_orbit(initial, modulus)["states"])


def affine_input(parity):
    form = old.center_numerator(old.word(5, parity, 0), parity)
    increments = []
    for i in range(len(old.variables(5, parity))):
        changed = old.center_numerator(old.word(5, parity, 1 << i), parity)
        assert changed[:2] == form[:2]
        increments.append((changed[2]-form[2], changed[3]-form[3]))
    return form, increments


def main():
    packed = json.loads(gzip.decompress((ROOT/BANDS).read_bytes()))
    bands = {batch["parity"]: batch for batch in packed["batches"] if batch["length"] == 5}
    batches, catalogue, orbit_ids, candidates = [], [], {}, []
    numeric_pairs, divisor_total, anchor_total = set(), 0, 0
    used_anchor_indices = set()
    last_exception = None
    for parity in ("odd", "even"):
        form, increments = affine_input(parity)
        band = bands[parity]
        assert band["baseline"] == list(form)
        envelope = positive_norm_envelope(form, increments)
        assert envelope["maximum_base"] == (5580 if parity == "odd" else 2127)
        low, high = envelope["nonpositive_columns"][0][0], envelope["nonpositive_columns"][-1][0]
        assert {row[0] for row in band["rows"]} == set(range(low, high+1, 4))
        limits = [[base, old.max_loop_repetitions(base)]
                  for base in range(2, envelope["maximum_base"]+1, 16)]
        for base, maximum in limits:
            numeric_pairs.update((n, base) for n in range(maximum+1))
        conics = []
        a, c = form[:2]
        for d, e, count in band["rows"]:
            assert (d+e) % 3 == 0
            coefficient = (a, c, d, e)
            assert old.norm_polynomial(coefficient)[0] <= 0
            _, common, z = old.normalized(coefficient)
            assert common == 1
            initial, anchors = column_data(a, c, d)
            targets = sorted(sign*value for value in positive_divisors(z) for sign in (-1, 1))
            divisor_total += len(targets)
            hits = [[target, anchors[target]] for target in targets if target in anchors]
            remaining = [target for target in targets if target not in anchors]
            used = []
            for modulus in MODULI:
                if not remaining:
                    break
                residues = orbit_residues(initial, modulus)
                following = [target for target in remaining if target % modulus in residues]
                if len(following) < len(remaining):
                    orbit = old.full_orbit(initial, modulus)
                    key = modulus, tuple(orbit["states"][0])
                    if key not in orbit_ids:
                        orbit_ids[key] = len(catalogue)
                        catalogue.append(orbit)
                    used.append(orbit_ids[key])
                if modulus == 149:
                    last_exception = {"form": list(coefficient), "targets_before": remaining,
                                      "targets_after": following,
                                      "retaining_orbit": old.full_orbit(initial, modulus)}
                remaining = following
            assert not remaining, (coefficient, remaining)
            anchor_total += len(hits)
            used_anchor_indices.update(n for _, n in hits)
            for _, n in hits:
                if n >= 0 and (pair := old.candidate(coefficient, n)) is not None:
                    numeric_pairs.add(tuple(pair))
                    candidates.append([parity, d, e, count, *pair])
            conics.append([d, e, z, used, hits])
        batches.append({"length": 5, "parity": parity, "baseline": list(form),
                        "increments": [list(row) for row in increments], "envelope": envelope,
                        "bounded_base_chain_limits": limits, "conic_rows": conics,
                        "band_forms": len(conics),
                        "band_word_multiplicity": sum(row[2] for row in band["rows"])})
        print(compact({"parity": parity, "forms": len(conics),
                       "numeric_pairs_so_far": len(numeric_pairs)}), flush=True)
    numeric = [old.numeric_frontier(5, n, base) for n, base in sorted(numeric_pairs)]
    assert all(layer["edges"] == layer["states"] for row in numeric for layer in row["layers"])
    accepted = [case for row in numeric for case in row["accepted"]]
    assert [(r["n"], r["base"], r["parity"], r["integer_witness"]["value"]) for r in accepted] == [
        (0, 2, "odd", "593"), (0, 2, "odd", "1169"),
        (0, 27026, "odd", "1025828900297156290971136394580055633676909239895941696907"),
        (1, 2, "odd", "2225"), (1, 2, "even", "1201"), (1, 2, "odd", "2705")]
    sources = [BANDS, "results/suffix_band_compression_validation.json",
               "docs/dyadic-five-suffixes.md", "lychrelf/suffix_norm_envelopes.py",
               "scripts/certify_dyadic_five_suffixes.py", "tests/test_suffix_norm_envelopes.py",
               "scripts/certify_dyadic_four_suffixes.py", "results/dyadic_four_suffixes.json.gz",
               "results/dyadic_four_suffixes_validation.json", "results/dyadic_index_isometry.json",
               "results/dyadic_index_isometry_validation.json"]
    report = {
        "status": "all_index_five_edge_suffix_classification_certified",
        "scope": "Exactly five suffix edges after the specified dyadic boundary, over all integer bases and legal hierarchy indices. Together with the frozen shorter classification, eight distinct binary fixed-width cores and one base-27026 core accept through five edges. No new ordinary Lychrel family or classification of arbitrary suffix length is asserted.",
        "suffix_length": 5, "hierarchy_index_cutoff": None, "base_cutoff": None,
        "batches": batches, "complete_modular_orbits": catalogue,
        "conic_row_order": ["d", "e", "primitive_odd_constant", "excluding_orbit_ids", "target_anchor_pairs"],
        "numeric_candidate_forms": sorted(candidates), "numeric_frontiers": numeric,
        "accepted": accepted, "last_modular_exception": last_exception,
        "totals": {"band_forms": sum(batch["band_forms"] for batch in batches),
                   "band_word_multiplicity": sum(batch["band_word_multiplicity"] for batch in batches),
                   "all_word_parity_assignments": 2**34+2**30,
                   "signed_divisor_targets": divisor_total, "exact_anchor_hits": anchor_total,
                   "used_anchor_indices": sorted(used_anchor_indices),
                   "complete_modular_orbits": len(catalogue),
                   "complete_modular_states": sum(len(row["states"]) for row in catalogue),
                   "numeric_candidate_forms": len(candidates), "numeric_frontiers": len(numeric),
                   "numeric_layers": sum(len(row["layers"]) for row in numeric),
                   "numeric_states": sum(layer["states"] for row in numeric for layer in row["layers"]),
                   "merged_numeric_histories": 0, "five_edge_acceptances": len(accepted)},
        "budgets": {"anchor_probe_range": [MIN_ANCHOR, MAX_ANCHOR],
                    "modular_orbit_cap": old.ORBIT_CAP, "attempted_moduli": list(MODULI),
                    "trial_prime_limit": TRIAL_LIMIT, "numeric_frontier_cap": None,
                    "no_incomplete_orbit_used": True},
        "sources_sha256": {name: sha256((ROOT/name).read_bytes()).hexdigest() for name in sources}}
    (ROOT/OUTPUT).write_bytes(gzip.compress((compact(report)+"\n").encode(), mtime=0))
    print(compact({"status": report["status"], **report["totals"]}), flush=True)


if __name__ == "__main__":
    main()
