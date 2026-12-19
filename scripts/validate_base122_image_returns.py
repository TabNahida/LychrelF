"""Independently replay retained finite witnesses; UNSAT supplies no theorem."""
from collections import Counter
from hashlib import sha256
import gzip
import json
from pathlib import Path
import sys

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))
from scripts.probe_base122_image_returns import CASES, problem_for
from scripts.validate_binary_guarded_returns import preserve

CHECKPOINT = 'results/twisted_checkpoint_verification.json'
CHECKPOINT_SHA = '83b132e6af0fcdf259f4bfb4500fb5f7ab0198a1486ae650afd2a4094440fdb3'
CERTIFICATE = 'results/base122_image_returns_certificate.json.gz'
RANK_CERTIFICATE = 'results/base122_padding_rank_certificate.json.gz'
RANK_CERTIFICATE_SHA = '72a74538dc4a6d0e36218d6f4119ecf8b098242199497ee6a5a71d97f3421368'
RANK_REPORT = 'results/base122_padding_rank_validation.json'
RANK_REPORT_SHA = 'eb2342160f8ef68d51856ab757b7e9ae8bd98b56e3e2812ff6255b367e544d06'
FILES = {CHECKPOINT, 'lychrelf/base122_image_return_search.py',
         'lychrelf/base122_center_images.py', 'scripts/probe_base122_image_returns.py',
         'scripts/certify_base122_image_returns.py', 'scripts/validate_base122_image_returns.py',
         'tests/test_base122_image_returns.py', 'docs/base122-image-returns.md',
         'docs/base122-center-images.md', 'docs/base122-center-return-residues.md',
         'scripts/validate_binary_guarded_returns.py', 'scripts/validate_binary_flexible_returns.py',
         'results/base122_center_images_certificate.json.gz',
         'results/base122_image_returns_solver_probe.json',
         'results/base122_image_returns_solver_queries.json.gz',
         RANK_CERTIFICATE, RANK_REPORT, 'docs/base122-padding-rank.md'}


def digest(path): return sha256(Path(path).read_bytes()).hexdigest()


def check_rank_claims(certificate, report):
    assert certificate['schema'] == 'base122-padding-rank-v1'
    for data in (certificate, report):
        assert data['checkpoint'] == CHECKPOINT and data['checkpoint_sha256'] == CHECKPOINT_SHA
        assert data['preserved_non_overview_bindings'] == 3214
        assert data['all_positive_half_block_return_cycles_excluded'] is True
        assert data['exceptional_modular_block_counts_included'] is True
        for field in ('all_broad_orbits_terminate_asserted',
                      'all_self_similarity_mechanisms_excluded_asserted',
                      'ordinary_lychrel_existence_asserted'):
            assert data[field] is False
    for field in ('backward_padding_rigidity_on_L', 'padding_rank_nonincreasing_on_L',
                  'positive_half_block_edges_decrease_rank_by_block_count',
                  'L_membership_unchanged_by_positive_padding', 'all_actual_broad_outputs_belong_to_L'):
        assert certificate[field] is True
    assert certificate['all_narrow_orbits_terminate_asserted'] is False
    assert report['status'] == 'base122_padding_rank_independently_verified'
    assert report['certificate'] == RANK_CERTIFICATE
    assert report['certificate_sha256'] == RANK_CERTIFICATE_SHA
    assert report['new_producer_arithmetic_imported'] is False


def rank_dependency():
    assert digest(ROOT/RANK_CERTIFICATE) == RANK_CERTIFICATE_SHA
    assert digest(ROOT/RANK_REPORT) == RANK_REPORT_SHA
    certificate = json.loads(gzip.decompress((ROOT/RANK_CERTIFICATE).read_bytes()))
    report = json.loads((ROOT/RANK_REPORT).read_text())
    check_rank_claims(certificate, report)
    for name, expected in certificate['source_hashes'].items(): assert digest(ROOT/name) == expected, name
    return {'certificate': RANK_CERTIFICATE, 'certificate_sha256': RANK_CERTIFICATE_SHA,
            'validation_report': RANK_REPORT, 'validation_report_sha256': RANK_REPORT_SHA,
            'all_positive_half_block_return_cycles_excluded': True,
            'exceptional_modular_block_counts_included': True,
            'rank_certificate_source_bindings_rechecked': True,
            'full_rank_reconstruction_rerun': False}


def digits(value, width):
    assert type(value) is int and type(width) is int and width >= 0 and 0 <= value < 122**width
    output = []
    for _ in range(width): value, d = divmod(value, 122); output.append(d)
    return output


def integer_step(value, width):
    word = digits(value, width); power = 122**width
    reversed_value = sum(d*122**i for i, d in enumerate(reversed(word)))
    h = value+reversed_value+1-power
    if not 0 <= h < power: return None
    reversed_h = sum(d*122**i for i, d in enumerate(reversed(digits(h, width))))
    return 113*power-1-h-reversed_h, width+1


def integer_radial(value, width):
    word = digits(value, width)
    return [word[i]+word[-1-i] for i in range(width//2)], word[width//2] if width % 2 else None


def padded(radial, half_blocks):
    pairs, middle = radial
    result = []
    for j in range(half_blocks): result += [199,109,129,116] if j % 2 == 0 else [43,133,113,126]
    result += [242-s for s in pairs] if half_blocks % 2 else pairs
    return result, 121-middle if half_blocks % 2 and middle is not None else middle


def lifetime(value, width, cap=4096):
    current = value, width
    for count in range(cap):
        following = integer_step(*current)
        if following is None: return count
        current = following
    raise AssertionError('finite witness did not terminate within validation cap')


def unpad(radial):
    pairs, middle = radial
    if pairs[:4] != [199,109,129,116]: return None
    return [242-s for s in pairs[4:]], None if middle is None else 121-middle


def padding_depth(radial):
    depth = 0
    while (following := unpad(radial)) is not None:
        radial = following; depth += 1
    return depth


def realize(radial):
    pairs, middle = radial
    word = [min(s,121) for s in pairs]+([] if middle is None else [middle])+[max(s-121,0) for s in reversed(pairs)]
    return sum(d*122**i for i,d in enumerate(word)), len(word)


def check_witness(record):
    width = record['width']; blocks = record['half_blocks']; cycle = record['cycle']
    witness = record['witness']; vertices = witness['vertices']; edges = witness['edges']
    count = len(blocks) if cycle else len(blocks)+1
    assert len(vertices) == count and len(edges) == len(blocks)
    assert witness['is_cycle'] is cycle and witness['all_vertices_in_L'] is True
    assert witness['literal_replay_passed'] is True
    lifetimes, depths, peeled_orbits, rank_slacks = [], [], [], []
    for vertex in vertices:
        assert vertex['width'] == width and vertex['preimage_width'] == width+7
        radial = integer_radial(vertex['center'], width)
        assert [radial[0], radial[1]] == vertex['radial']
        image = integer_step(vertex['preimage'], width+7)
        assert image is not None and list(image) == vertex['preimage_output']
        assert integer_radial(*image) == padded(radial, 1)
        # This actual preimage independently certifies membership in L.
        lifetimes.append(lifetime(vertex['center'], width))
        depths.append(padding_depth(radial))
    for j, (edge, k) in enumerate(zip(edges, blocks)):
        destination = (j+1) % count
        slack = depths[j]-k-depths[destination]
        assert slack >= 0
        rank_slacks.append(slack)
        assert edge['source_vertex'] == j and edge['target_vertex'] == destination
        assert edge['half_blocks'] == k and len(edge['literal_orbit']) == 8*k+1
        current = vertices[j]['center'], width
        assert list(current) == edge['literal_orbit'][0]
        for row in edge['literal_orbit'][1:]:
            current = integer_step(*current)
            assert current is not None and list(current) == row
        assert integer_radial(*current) == padded(integer_radial(vertices[destination]['center'], width), k)
        core = unpad(integer_radial(vertices[j]['center'], width))
        if core is not None and k == 1:
            core_current = realize(core); trace = [list(core_current)]
            for _ in range(8):
                core_current = integer_step(*core_current)
                assert core_current is not None
                trace.append(list(core_current))
            assert integer_radial(*core_current) == integer_radial(vertices[destination]['center'], width)
            peeled_orbits.append(trace)
    if record['forbid_initial_half_prefix']:
        assert vertices[0]['radial'][0][:4] != [199,109,129,116]
    return {'width': width, 'half_blocks': blocks, 'is_cycle': cycle,
            'vertices': count, 'literal_maps_replayed': sum(8*k for k in blocks)+count,
            'vertex_successful_lifetimes': lifetimes, 'vertex_U_padding_depths': depths,
            'peeled_source_eight_map_orbits': peeled_orbits, 'edge_rank_inequality_slacks': rank_slacks}


def check_records(records, queries):
    assert len(records) == len(queries) == len(CASES) == 41
    witnessed = []
    for index, (case, record, archived_query) in enumerate(zip(CASES, records, queries)):
        problem = problem_for(case)
        assert record['category'] == case[0]
        assert archived_query == problem['smt2']
        for key, value in problem.items():
            if key in ('smt2', 'vertex_variables', 'preimage_variables'): continue
            assert record[key] == json.loads(json.dumps(value)), (index, key)
        assert record['query_sha256'] == sha256(archived_query.encode()).hexdigest()
        assert record['query_bytes'] == len(archived_query.encode())
        assert record['status'] in ('sat','unsat','unknown')
        assert record['solver_unsat_used_as_proof'] is False
        assert record['unsat_independently_certified'] is False
        if record['status'] == 'sat':
            result = check_witness(record); result['record_index'] = index; witnessed.append(result)
        else:
            assert 'witness' not in record
    return witnessed


def validate(data, bindings=True):
    if bindings:
        assert digest(ROOT/CHECKPOINT) == data['checkpoint_sha256'] == CHECKPOINT_SHA
        assert data['checkpoint'] == CHECKPOINT
        assert preserve(json.loads((ROOT/CHECKPOINT).read_text())) == data['preserved_non_overview_bindings'] == 3214
        assert set(data['source_hashes']) == FILES
        for name, expected in data['source_hashes'].items(): assert digest(ROOT/name) == expected, name
    assert data['schema'] == 'base122-image-return-certificate-v1'
    assert data['solver_unsat_used_as_proof'] is False and data['infinite_seed_found'] is False
    dependency = rank_dependency()
    assert data['padding_rank_dependency'] == dependency
    diagnostics = json.loads((ROOT/'results/base122_image_returns_solver_probe.json').read_text())
    assert diagnostics['schema'] == 'base122-image-return-probe-v1'
    assert diagnostics['solver_unsat_used_as_proof'] is False and diagnostics['unsat_independently_certified'] is False
    queries = json.loads(gzip.decompress((ROOT/'results/base122_image_returns_solver_queries.json.gz').read_bytes()))
    records = diagnostics['records']; witnessed = check_records(records, queries)
    assert witnessed == data['finite_witnesses']
    counts = dict(Counter(record['status'] for record in records))
    assert data['query_status_counts'] == counts
    assert data['positive_cycle_found'] is False and not any(w['is_cycle'] for w in witnessed)
    return {'status': 'base122_image_returns_verified', 'queries_bound': len(queries),
            'query_status_counts': counts, 'finite_witnesses': witnessed,
            'all_sat_vertices_have_literal_U_preimages': True,
            'independent_whole_integer_replay': True,
            'padding_rank_dependency': dependency,
            'finite_witness_rank_inequalities_checked': True,
            'query_regeneration_shares_producer_encoding': True,
            'solver_unsat_used_as_proof': False, 'positive_cycle_found': False,
            'infinite_seed_found': False}


def main():
    data = json.loads(gzip.decompress((ROOT/CERTIFICATE).read_bytes()))
    report = validate(data)
    report.update(certificate=CERTIFICATE, certificate_sha256=digest(ROOT/CERTIFICATE),
                  checkpoint=CHECKPOINT, checkpoint_sha256=CHECKPOINT_SHA,
                  preserved_non_overview_bindings=3214)
    (ROOT/'results/base122_image_returns_validation.json').write_text(json.dumps(report, indent=2)+'\n')
    print(json.dumps(report))


if __name__ == '__main__': main()
