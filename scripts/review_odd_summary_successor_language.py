"""Bounded source/proof audit controls, not the large successor census."""
from hashlib import sha256
from itertools import product
from pathlib import Path
import json
import sys

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))
from scripts.verify_odd_summary_successor_language import (
    J_EVEN, J_ODD, RECIPES, RELATION, affine_witnesses, finite_upper_checks,
)

NOTE = 'docs/odd-summary-successor-language-review.md'
SCRIPT = 'scripts/review_odd_summary_successor_language.py'
REPORT = 'results/odd_summary_successor_language_review.json'


def reverse(x, width, base):
    value = 0
    for _ in range(width):
        x, digit = divmod(x, base)
        value = value*base+digit
    assert x == 0
    return value


def word_value(word, base):
    return sum(d*base**j for j, d in enumerate(word))


def summary(x, width, base):
    B = base**width
    raw = x+reverse(x, width, base)
    bits = []
    for alpha in (0, 1):
        e, v = divmod(raw+alpha, B)
        total = v+reverse(v, width, base)
        bits.extend((e, total//B, (total+1)//B))
    return ''.join(map(str, bits))


def Q(x, width, base):
    v = x+reverse(x, width, base)
    if v >= base**width:
        return None
    return v+reverse(v, width, base)+1


def bounded_profiles():
    base = 19
    profiles = defined = language_checks = 0
    edges = set()
    for width in range(1, 5):
        for radial in product(range(2*base-1), repeat=width//2):
            for middle in (range(base) if width % 2 else (0,)):
                word = [0]*width
                if width % 2:
                    word[width//2] = middle
                for j, pair in enumerate(radial):
                    word[j], word[-1-j] = min(pair, base-1), max(0, pair-base+1)
                x = word_value(word, base)
                source = summary(x, width, base)
                larger_image = x+reverse(x, width, base)+1
                expected = J_EVEN if (width+1) % 2 == 0 else J_ODD
                assert summary(larger_image, width+1, base) in expected
                language_checks += 1
                image = Q(x, width, base)
                assert (image is None) == (source[0] == '1')
                profiles += 1
                if image is None:
                    continue
                target = summary(image, width+1, base)
                assert target in RELATION[width % 2][source]
                edges.add((width % 2, source, target))
                defined += 1
                if source == '001011':
                    assert image == base**width
                if source == '011100':
                    assert image == 2*base**width-1
                if source == '000001':
                    assert image == base**width-1-base**(width-1)
                    assert target == ('011011' if width == 1 else '111100')
    assert profiles == 2128
    return dict(base=base, positive_source_widths_inclusive=[1, 4],
                complete_radial_profiles=profiles, defined_q_profiles=defined,
                larger_image_language_checks=language_checks,
                distinct_edges_observed=len(edges),
                all_44_edges_required_at_these_widths=False)


def independent_recipe_checks():
    parameters = (1, 4, 17, 1024, 10**25)
    checks = 0
    for t in parameters:
        base = 16*t+3
        for parity, source, target, recipe in RECIPES:
            word = [a*t+c for a, c in recipe]
            assert all(0 <= digit < base for digit in word)
            assert len(word) % 2 == parity
            value = word_value(word, base)
            assert summary(value, len(word), base) == source
            image = Q(value, len(word), base)
            assert image is not None
            assert summary(image, len(word)+1, base) == target
            checks += 1
    return dict(parameters=parameters, integer_witness_checks=checks)


def main():
    upper = finite_upper_checks()
    affine = affine_witnesses()
    assert affine['witness_count'] == 44
    edge_counts = {str(p): sum(map(len, rows.values())) for p, rows in RELATION.items()}
    assert edge_counts == {'0': 20, '1': 24}
    induced = {str(p): sum(len(targets) for s, targets in RELATION[p].items()
                         if s in (J_EVEN if p == 0 else J_ODD)) for p in (0, 1)}
    assert induced == {'0': 19, '1': 20}
    report = dict(status='passed', audited_proof_scope='b=16t+3, integer t>=1; all positive source widths',
                  producer_finite_upper_components=len(upper),
                  producer_unbounded_affine_witnesses=affine['witness_count'],
                  source_parity_edge_counts=edge_counts, induced_edge_counts=induced,
                  independent_complete_profiles=bounded_profiles(),
                  independent_recipes=independent_recipe_checks(),
                  producer_large_profile_product_replayed=False,
                  image_source_predecessor_attainment_asserted=False,
                  path_attainment_asserted=False,
                  universal_D4_return_exclusion_asserted=False)
    bound = (NOTE, SCRIPT, 'docs/odd-summary-successor-language.md',
             'scripts/verify_odd_summary_successor_language.py',
             'docs/inner-carry-summary-monoid.md',
             'scripts/verify_inner_carry_summary_monoid.py')
    report['source_sha256'] = {name: sha256((ROOT/name).read_bytes()).hexdigest() for name in bound}
    (ROOT/REPORT).write_text(json.dumps(report, indent=2)+'\n')
    print(json.dumps(report, indent=2))


if __name__ == '__main__':
    main()
