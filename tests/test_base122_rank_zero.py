"""Mutation controls for exact combined rank-zero prefix graphs."""
from copy import deepcopy
import gzip,json
from pathlib import Path
import unittest
from scripts.validate_base122_rank_zero import validate, rebuild, check_trace, freeze

ROOT=Path(__file__).resolve().parents[1]


class RankZeroTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.data=json.loads(gzip.decompress((ROOT/'results/base122_rank_zero_certificate.json.gz').read_bytes()))
        frozen=json.loads(gzip.decompress((ROOT/'results/base122_recurrent_centers_certificate.json.gz').read_bytes()))
        cls.live={0:{()}}|{r['depth']:{tuple(w) for w in r['live_vertices']} for r in frozen['prefix_layers']}

    def test_independent_complete_reconstruction(self):
        result=validate(self.data,bindings=False)
        self.assertEqual(result['refined_graph']['cyclic_vertices'],404)
        self.assertEqual(result['refined_graph']['maximum_first_entry_maps'],20)

    def test_deleted_endpoint_rejected(self):
        row=deepcopy(self.data['refined_graph']);row['labelled_endpoints'].pop()
        with self.assertRaises(AssertionError):rebuild(row,self.live,True)

    def test_wrong_branch_rejected(self):
        row=deepcopy(self.data['refined_graph']);row['edges'][0][2]^=1
        with self.assertRaises(AssertionError):rebuild(row,self.live,True)

    def test_deleted_adaptive_expansion_rejected(self):
        row=deepcopy(self.data['refined_graph']);row['expanded_prefix_paths'].pop()
        with self.assertRaises(AssertionError):rebuild(row,self.live,True)

    def test_lost_image_frontier_rejected(self):
        row=deepcopy(self.data['refined_graph']);row['image_frontiers'][0]=[]
        with self.assertRaises(AssertionError):rebuild(row,self.live,True)

    def test_forged_recurrent_vertex_rejected(self):
        row=deepcopy(self.data['refined_graph'])
        absent=next(i for i in range(len(row['words'])) if i not in row['cyclic_components'][0])
        row['cyclic_components'][0].append(absent)
        with self.assertRaises(AssertionError):rebuild(row,self.live,True)

    def test_wrong_entry_rank_rejected(self):
        row=deepcopy(self.data['refined_graph']);row['maximum_first_entry_maps']=19
        with self.assertRaises(AssertionError):rebuild(row,self.live,True)

    def test_wrong_branch_rank_rejected(self):
        row=deepcopy(self.data['refined_graph']);row['branch_bounds'][-1]['maximum']=6
        with self.assertRaises(AssertionError):rebuild(row,self.live,True)

    def test_literal_witness_mutation_rejected(self):
        rows=deepcopy(self.data['sharp_seven_narrow_trace']);rows[3]['state'][0]+=1
        graph=self.data['refined_graph']
        with self.assertRaises(AssertionError):check_trace(rows,freeze(graph['words']),set(graph['cyclic_components'][0]))

    def test_realizability_overclaim_rejected(self):
        data=deepcopy(self.data);data['graph_paths_asserted_realizable']=True
        with self.assertRaises(AssertionError):validate(data,bindings=False)


if __name__=='__main__':unittest.main()
