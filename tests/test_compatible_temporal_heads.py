"""Completeness, rank and scope regressions for temporal-prefix forcing."""
from copy import deepcopy
import gzip,json
from pathlib import Path
import unittest
from scripts.validate_compatible_temporal_heads import verify_graph,verify

ROOT=Path(__file__).resolve().parents[1]


class CompatibleTemporalHeadsTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.data=json.loads(gzip.decompress((ROOT/'results/compatible_temporal_heads_certificate.json.gz').read_bytes()))

    def test_complete_graphs(self):
        result=verify(self.data)
        self.assertEqual([r.get('forcing_radius') for r in result['graphs']],[50,36,None])

    def test_missing_edge_rejected(self):
        row=deepcopy(self.data['graphs'][2]);row['edges'].pop();row['edge_count']-=1
        with self.assertRaises(AssertionError):verify_graph(row)

    def test_false_dead_rank_rejected(self):
        row=deepcopy(self.data['graphs'][2]);i=next(i for i,r in enumerate(row['dead_path_ranks']) if r is not None)
        row['dead_path_ranks'][i]+=1
        with self.assertRaises(AssertionError):verify_graph(row)

    def test_false_nonstationary_ray_rejected(self):
        row=deepcopy(self.data['graphs'][2]);row['nonstationary_ray_path'][0][2][0]+=1
        with self.assertRaises(AssertionError):verify_graph(row)

    def test_false_short_forcing_radius_rejected(self):
        row=deepcopy(self.data['graphs'][0]);row['forcing_radius']=49
        with self.assertRaises(AssertionError):verify_graph(row)

    def test_missing_bad_state_rejected(self):
        row=deepcopy(self.data['graphs'][0]);row['bad_terminal_states'].pop()
        with self.assertRaises(AssertionError):verify_graph(row)

    def test_unsupported_all_period_claim_rejected(self):
        data=deepcopy(self.data);data['all_temporal_periods_classified']=True
        with self.assertRaises(AssertionError):verify(data,bindings=False)

    def test_unsupported_infinite_seed_claim_rejected(self):
        data=deepcopy(self.data);data['infinite_finite_Q_seed_asserted']=True
        with self.assertRaises(AssertionError):verify(data,bindings=False)


if __name__=='__main__':unittest.main()
