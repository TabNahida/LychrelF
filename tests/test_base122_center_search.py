"""Coverage, actual edge replay, and false-scope regressions."""
from copy import deepcopy
import gzip,json
from pathlib import Path
import unittest
from lychrelf.base122_center_search import step,return_target,radial,query
from scripts.validate_base122_center_search import validate,check_census,source_count,integer_step,check_half_padding
ROOT=Path(__file__).resolve().parents[1]


class Base122CenterSearchTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):cls.data=json.loads(gzip.decompress((ROOT/'results/base122_center_search_certificate.json.gz').read_bytes()))

    def test_bound_certificate_and_integer_replays(self):
        report=validate(self.data,rebuild=False)
        self.assertEqual(report['census_rows'],10)
        self.assertEqual(report['census_sources'],86097312)
        self.assertEqual(report['sat_edges_integer_replayed'],1)

    def test_generating_function_counts_against_complete_small_radial_sets(self):
        for width in range(4):
            for modulus in (1,11,121):
                count=0
                for s in range(243 if width>=2 else 1):
                    for middle in range(122 if width%2 else 1):
                        if (s+middle-95)%modulus:continue
                        if width%2 and (s+(-1)**(width//2)*middle)%123!=112:continue
                        count+=1
                self.assertEqual(source_count(width,modulus),count)

    def test_altered_source_count_rejected(self):
        rows=deepcopy(self.data['census']);rows[8]['sources']+=1
        with self.assertRaises(AssertionError):check_census(rows)

    def test_altered_failure_histogram_rejected(self):
        rows=deepcopy(self.data['census']);rows[6]['failure_times'][0]+=1
        with self.assertRaises(AssertionError):check_census(rows)

    def test_false_termination_witness_rejected(self):
        rows=deepcopy(self.data['census']);rows[7]['witness_middle']=34
        with self.assertRaises(AssertionError):check_census(rows)

    def test_actual_half_block_edge_and_nonclosure(self):
        value=1551506510382796575820563
        self.assertEqual(return_target(value,12,half_blocks=True),((197,150,144,186,226,188),None))
        self.assertNotEqual(return_target(value,12,half_blocks=True),radial(value,12))
        current=value,12
        for _ in range(98):current=integer_step(*current);self.assertIsNotNone(current)
        self.assertIsNone(integer_step(*current))

    def test_omitted_half_padding_terminal_branch_rejected(self):
        layers=deepcopy(self.data['half_padding_layers']);layers[1][-1].pop()
        with self.assertRaises(AssertionError):check_half_padding(layers)

    def test_empty_center_uses_broad_branch(self):
        self.assertEqual(step(0,0),(112,1))
        self.assertEqual(integer_step(0,0),(112,1))

    def test_query_keeps_half_and_full_targets_distinct(self):
        half=query(12,half_blocks=True);full=query(12)
        self.assertEqual(half['successful_maps_required'],8)
        self.assertEqual(full['successful_maps_required'],16)
        self.assertNotEqual(half['query_digest'],full['query_digest'])

    def test_uncertified_unsat_cannot_be_promoted(self):
        data=deepcopy(self.data);data['solver_unsat_used_as_proof']=True
        with self.assertRaises(AssertionError):validate(data,bindings=False,rebuild=False)

    def test_unrestricted_width_nine_exclusion_rejected(self):
        data=deepcopy(self.data);data['all_mixed_half_block_cycles_excluded_through_width']=9
        with self.assertRaises(AssertionError):validate(data,bindings=False,rebuild=False)


if __name__=='__main__':unittest.main()
