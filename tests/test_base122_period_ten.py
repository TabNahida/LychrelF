"""Complete period-ten validation and meaningful corruption/scope controls."""
import copy
import gzip
import json
from pathlib import Path
import unittest

from lychrelf.base122_period_ten import parse as producer_parse
from scripts.validate_base122_period_ten import (
    CERTIFICATE, GRAPH, check_graph, independent_graph_bytes, parse, verify, verify_scope,
)


class PeriodTenTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        root=Path(__file__).resolve().parents[1]
        cls.raw=gzip.decompress((root/GRAPH).read_bytes())
        cls.data=json.loads(gzip.decompress((root/CERTIFICATE).read_bytes()))

    def test_complete_independent_reconstruction(self):
        counts=verify(self.data,self.raw,bindings=False)
        self.assertEqual(counts['vertices'],176588)
        self.assertEqual(counts['labelled_edges'],180090)
        self.assertEqual(counts['rank_zero_return_radius'],102)

    def test_separate_binary_parsers(self):
        p,root,states,edges=producer_parse(self.raw)
        self.assertEqual(p,10)
        self.assertEqual((root,states,edges),parse(self.raw))

    def test_truncated_binary_rejected(self):
        with self.assertRaises(AssertionError):
            parse(self.raw[:-1])

    def test_trailing_binary_rejected(self):
        with self.assertRaises(AssertionError):
            parse(self.raw+b'\0')

    def test_changed_complete_graph_rejected(self):
        changed=bytearray(self.raw)
        changed[40]^=1
        self.assertNotEqual(bytes(changed),independent_graph_bytes())
        with self.assertRaises(AssertionError):
            check_graph(self.data,bytes(changed))

    def test_invented_vertex_count_rejected(self):
        changed=dict(self.data)
        changed['vertices']+=1
        with self.assertRaises(AssertionError):
            check_graph(changed,self.raw)

    def test_witness_edge_mutation_rejected(self):
        changed=copy.deepcopy(self.data)
        changed['abstract_rank_zero_longest_witness_edges'][0]=changed['labelled_edges']
        with self.assertRaises(AssertionError):
            check_graph(changed,self.raw)

    def test_period_gap_and_type_mutations_rejected(self):
        for key,value in [('completed_periods',[10,13]),
                          ('combined_classified_periods',list(range(1,14))),
                          ('search_state_cap',10000000.0),
                          ('search_cap_reached',0),
                          ('complete_graph_required',1),
                          ('rank_zero_return_radius',101),
                          ('state_counts_by_primitive_row_period',[[1,8],[2,2],[5,1208],[10,175371]])]:
            changed=dict(self.data);changed[key]=value
            with self.assertRaises(AssertionError):
                verify_scope(changed)

    def test_scope_overclaims_rejected(self):
        for key in ('abstract_witness_asserted_actual_finite_center',
                    'period_above_twelve_excluded','all_period_periodic_limits_excluded',
                    'aperiodic_limits_excluded','all_width_termination_asserted',
                    'finite_center_acceptance_inferred','ordinary_lychrel_existence_asserted'):
            changed=dict(self.data);changed[key]=True
            with self.assertRaises(AssertionError):
                verify_scope(changed)


if __name__ == '__main__':
    unittest.main()
