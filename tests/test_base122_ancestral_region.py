"""Controls for delayed ancestry and necessary recurrent graph claims."""
from copy import deepcopy
import gzip
import json
from pathlib import Path
import unittest
from lychrelf.base122_ancestral_region import allowed
from scripts.validate_base122_ancestral_region import (
    validate, verify_stage, verify_claims, freeze, graph_analysis, tarjan, admissible,
)
ROOT=Path(__file__).resolve().parents[1]


class AncestralRegionTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.data=json.loads(gzip.decompress((ROOT/'results/base122_ancestral_region_certificate.json.gz').read_bytes()))

    def test_independent_complete_reconstruction(self):
        report=validate(self.data,bindings=False)
        self.assertEqual(report['adaptive_recurrent_vertices'],16350)
        self.assertEqual(report['total_entry_bound'],25)

    def test_delay_saturation(self):
        for word in ((121,122,112),(121,130,129),(233,241,136),(199,154),(224,121,122),()):
            for depth in range(len(word),len(word)+5):
                self.assertEqual(allowed(word,depth),admissible(word,depth))
                self.assertEqual(admissible(word,depth),admissible(word,len(word)))

    def test_negative_depth_rejected(self):
        with self.assertRaises(ValueError):allowed((121,),-1)

    def test_ancestry_is_stronger_than_L(self):
        for word in ((121,122,112),(121,130,128),(121,130,129),(233,241,136),(233,241,137)):
            self.assertTrue(allowed(word,0))
        # The recurrent exclusion may propagate along edges: direct rejection
        # of every excluded vertex is not assumed.
        self.assertTrue(allowed((126,116,101),0))
        self.assertFalse(allowed((126,116,101),1))

    def test_scc_independent_small_control(self):
        self.assertEqual(tarjan(5,[(0,1),(1,0),(1,2),(3,3),(4,0)]),((0,1),(3,)))

    def small_stage(self):
        endpoints=[(0,1,0,(),(),()),(1,0,1,(),(),()),(2,0,1,(),(),())]
        edges=[r[:3] for r in endpoints]
        row={'ancestry_depth':0,'retained_endpoint_indices':[0,1,2],
             'edges':edges,'analysis':graph_analysis(3,edges)}
        return json.loads(json.dumps(row)),endpoints

    def test_deleted_endpoint_rejected(self):
        row,endpoints=self.small_stage()
        with self.assertRaises(AssertionError):verify_stage(row,endpoints[:-1],3)

    def test_forged_ancestry_selection_rejected(self):
        row,endpoints=self.small_stage();row['retained_endpoint_indices'].pop()
        with self.assertRaises(AssertionError):verify_stage(row,endpoints,3)

    def test_component_and_branch_mutations_rejected(self):
        row,endpoints=self.small_stage()
        for field,value in (('recurrent_vertices',3),('maximum_entry_maps',0)):
            changed=deepcopy(row);changed['analysis'][field]=value
            with self.assertRaises(AssertionError):verify_stage(changed,endpoints,3)
        row['analysis']['branch_bounds'][0]['maximum']=2
        with self.assertRaises(AssertionError):verify_stage(row,endpoints,3)

    def test_claim_mutations_rejected(self):
        for field,value in (('finite_center_acceptance_inferred',True),
                            ('all_width_termination_asserted',True),('total_entry_bound',24),
                            ('fixed_prefix_ancestry_saturates_at_pair_length',False)):
            changed=dict(self.data);changed[field]=value
            with self.assertRaises(AssertionError):verify_claims(changed)


if __name__=='__main__':unittest.main()
