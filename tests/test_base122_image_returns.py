"""Arithmetic and mutation controls for image-compatible finite return records."""
from copy import deepcopy
from hashlib import sha256
import gzip
import json
from pathlib import Path
import unittest

from lychrelf.base122_image_return_search import modulus_for_cycle, query, replay
from scripts.validate_base122_image_returns import check_records, check_witness, integer_step, padding_depth, check_rank_claims, rank_dependency, RANK_CERTIFICATE, RANK_REPORT

ROOT = Path(__file__).resolve().parents[1]


class ImageReturnTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.records = json.loads((ROOT/'results/base122_image_returns_solver_probe.json').read_text())['records']
        cls.queries = json.loads(gzip.decompress((ROOT/'results/base122_image_returns_solver_queries.json.gz').read_bytes()))
        cls.sat = next(r for r in cls.records if r['status'] == 'sat')

    def test_all_exact_scopes_and_integer_witnesses(self):
        results = check_records(self.records, self.queries)
        self.assertEqual(len(results), 7)
        self.assertEqual([r['width'] for r in results], [10,12,16,20,11,13,17])
        self.assertTrue(all(r['vertex_U_padding_depths'] == [1,0] for r in results))
        self.assertTrue(all(r['edge_rank_inequality_slacks'] == [0] for r in results))
        self.assertTrue(all(not r['is_cycle'] for r in results))

    def test_exceptional_cycle_moduli(self):
        self.assertEqual([modulus_for_cycle(k) for k in (1,2,9,10,20,109,110,220)],
                         [121,121,121,11,11,121,None,None])
        for total, modulus in ((10,11),(110,None)):
            rows = [r for r in self.records if r['cycle'] and sum(r['half_blocks']) == total]
            self.assertEqual(len(rows), 2)
            self.assertTrue(all(r['cycle_modulus'] == modulus for r in rows))

    def test_preimage_mutation_rejected(self):
        bad = deepcopy(self.sat)
        bad['witness']['vertices'][0]['preimage'] += 1
        with self.assertRaises(AssertionError): check_witness(bad)

    def test_edge_interior_mutation_rejected(self):
        bad = deepcopy(self.sat)
        bad['witness']['edges'][0]['literal_orbit'][4][0] += 1
        with self.assertRaises(AssertionError): check_witness(bad)

    def test_missing_edge_step_rejected(self):
        bad = deepcopy(self.sat)
        del bad['witness']['edges'][0]['literal_orbit'][4]
        with self.assertRaises(AssertionError): check_witness(bad)

    def test_forged_cycle_rejected(self):
        bad = deepcopy(self.sat); bad['cycle'] = True
        bad['witness']['is_cycle'] = True
        with self.assertRaises(AssertionError): check_witness(bad)

    def test_missing_image_equation_rejected(self):
        records = deepcopy(self.records); words = list(self.queries)
        lines = words[0].splitlines(keepends=True)
        del lines[next(i for i, line in enumerate(lines) if line.startswith('(assert (= (bvadd p0_0 '))]
        words[0] = ''.join(lines)
        records[0]['query_sha256'] = sha256(words[0].encode()).hexdigest()
        records[0]['query_bytes'] = len(words[0].encode())
        with self.assertRaises(AssertionError): check_records(records, words)

    def test_unsupported_residue_filter_rejected(self):
        records = deepcopy(self.records)
        next(r for r in records if r['cycle'] and sum(r['half_blocks']) == 110)['cycle_modulus'] = 121
        with self.assertRaises(AssertionError): check_records(records, self.queries)

    def test_old_nonimage_source_rejected(self):
        # The old eight-map edge starts outside L, even though it is a valid return.
        with self.assertRaisesRegex(ValueError, 'outside residual image'):
            replay(12,(1,),False,[1551506510382796575820563,6794178622226264252568191],[0,0])

    def test_small_arithmetic_and_parameter_boundaries(self):
        self.assertEqual(integer_step(0,0), (112,1))
        self.assertEqual(padding_depth(([199,109,129,116,43,133,113,126],None)), 2)
        self.assertEqual(padding_depth(([],112)), 0)
        for args in ((-1,), (True,), (8,(0,)), (8,())):
            with self.assertRaises(ValueError): query(*args)
        with self.assertRaises(ValueError): query(7,forbid_initial_half_prefix=True)

    def test_frozen_rank_dependency(self):
        result = rank_dependency()
        self.assertTrue(result['all_positive_half_block_return_cycles_excluded'])
        self.assertFalse(result['full_rank_reconstruction_rerun'])

    def test_rank_dependency_mutations_rejected(self):
        certificate = json.loads(gzip.decompress((ROOT/RANK_CERTIFICATE).read_bytes()))
        report = json.loads((ROOT/RANK_REPORT).read_text())
        for field in ('backward_padding_rigidity_on_L', 'all_actual_broad_outputs_belong_to_L',
                      'positive_half_block_edges_decrease_rank_by_block_count'):
            bad = deepcopy(certificate); bad[field] = False
            with self.subTest(field=field), self.assertRaises(AssertionError): check_rank_claims(bad, report)
        for field, value in (('certificate_sha256','0'*64), ('status','unverified'),
                             ('preserved_non_overview_bindings',3213),
                             ('all_broad_orbits_terminate_asserted',True)):
            bad = deepcopy(report); bad[field] = value
            with self.subTest(field=field), self.assertRaises(AssertionError): check_rank_claims(certificate, bad)


if __name__ == '__main__': unittest.main()
