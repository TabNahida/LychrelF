"""Completeness, exact-center scope, and genuine period-four regressions."""
from copy import deepcopy
import gzip,json
from pathlib import Path
import unittest
from scripts.validate_compatible_higher_periods import validate,check_graph_and_analysis,check_centers,center_columns,check_boundary_layers
from lychrelf.compatible_higher_periods import center_map
ROOT=Path(__file__).resolve().parents[1]


class CompatibleHigherPeriodsTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.data=json.loads(gzip.decompress((ROOT/'results/compatible_higher_periods_certificate.json.gz').read_bytes()))

    def test_complete_independent_reconstruction(self):
        result=validate(self.data)
        self.assertTrue(result['full_graph_reconstructed'])
        self.assertEqual(result['noncritical_rays_exhausted'],4)
        self.assertEqual(result['exact_center_forcing_radius'],231)

    def test_missing_live_edge_rejected(self):
        graph=deepcopy(self.data['graph']);graph['live_edges'].pop()
        with self.assertRaises(AssertionError):check_graph_and_analysis(graph,self.data['analysis'])

    def test_false_short_forcing_radius_rejected(self):
        analysis=deepcopy(self.data['analysis']);analysis['four_map_forcing_radius']=66
        with self.assertRaises(AssertionError):check_graph_and_analysis(self.data['graph'],analysis)

    def test_false_uniform_margin_rejected(self):
        analysis=deepcopy(self.data['analysis']);analysis['live_prefix_margin']=186
        with self.assertRaises(AssertionError):check_graph_and_analysis(self.data['graph'],analysis)

    def test_omitted_noncritical_rotation_rejected(self):
        analysis=deepcopy(self.data['analysis']);analysis['noncritical_ray_prefixes'].pop()
        with self.assertRaises(AssertionError):check_graph_and_analysis(self.data['graph'],analysis)

    def test_altered_ray_phase_word_rejected(self):
        analysis=deepcopy(self.data['analysis']);analysis['necessary_rays'][0]['prefix_phase_words'][0][23]+=1
        with self.assertRaises(AssertionError):check_graph_and_analysis(self.data['graph'],analysis)

    def test_false_center_domain_count_rejected(self):
        controls=deepcopy(self.data['center_complement_controls']);controls[-1]['defined_phase_zero_sources']-=1
        with self.assertRaises(AssertionError):check_centers(controls)

    def test_omitted_broad_terminal_branch_rejected(self):
        records=deepcopy(self.data['complete_center_boundary_layers'])
        records[1]['layers'][-1].pop()
        with self.assertRaises(AssertionError):check_boundary_layers(records,self.data['analysis']['necessary_rays'][0])

    def test_false_broad_center_branch_count_rejected(self):
        controls=deepcopy(self.data['broad_center_complement_controls'])
        controls[0]['terminal_branch_counts']=[0,0]
        with self.assertRaises(AssertionError):check_centers(controls,broad=True)

    def test_stationary_padding_on_every_one_digit_center_in_domain(self):
        pattern=(199,109,129,116,43,133,113,126)
        low=[min(s,121) for s in pattern];high=[max(s-121,0) for s in reversed(pattern)]
        checked=0
        for c in range(122):
            inner=center_map(c,1,0)
            if inner is None:continue
            word=low+[c]+high
            value=sum(d*122**i for i,d in enumerate(word))
            outer=center_map(value,len(word),0)
            self.assertIsNotNone(outer)
            F_outer=122**(len(word)+1)-1-outer
            F_inner=122**2-1-inner
            digits=[]
            for _ in range(len(word)+1):F_outer,d=divmod(F_outer,122);digits.append(d)
            self.assertEqual(tuple(digits[i]+digits[-i-1] for i in range(8)),pattern)
            middle=sum(d*122**i for i,d in enumerate(digits[8:-8]))
            self.assertEqual(middle,F_inner);checked+=1
        self.assertEqual(checked,31)

    def test_broad_to_narrow_padding_including_empty_center(self):
        pattern=(199,109,129,116,43,133,113,126)
        counts=[]
        for width in (0,1):
            checked=0
            for c in range(122**width):
                inner=center_map(c,width,0,broad=True)
                if inner is None:continue
                for extreme in (False,True):
                    low=[min(s,121) if extreme else max(s-121,0) for s in pattern]
                    high=[s-d for s,d in zip(pattern,low)]
                    word=low+([c] if width else [])+list(reversed(high))
                    value=sum(d*122**i for i,d in enumerate(word))
                    outer=center_map(value,len(word),0)
                    self.assertIsNotNone(outer)
                    value=122**(len(word)+1)-1-outer
                    output=[]
                    for _ in range(len(word)+1):value,d=divmod(value,122);output.append(d)
                    self.assertEqual(tuple(output[i]+output[-i-1] for i in range(8)),pattern)
                    self.assertEqual(sum(d*122**i for i,d in enumerate(output[8:-8])),122**(width+1)-1-inner)
                checked+=1
            counts.append(checked)
        self.assertEqual(counts,[1,61])

    def test_literal_head_transport_for_both_extreme_digit_splits(self):
        ray=self.data['analysis']['necessary_rays'][0]
        heads=ray['prefix_phase_words'];rows=ray['boundary_rows']
        checked=0
        for phase in range(4):
            for c in range(122):
                expected=center_columns(c,1,rows[phase])
                if expected is None:continue
                for use_high_low_digit in (False,True):
                    low=[min(s,121) if use_high_low_digit else max(s-121,0) for s in heads[phase]]
                    high=[s-d for s,d in zip(heads[phase],low)]
                    source=low+[c]+list(reversed(high))
                    first=[];carry=0
                    for a,b in zip(source,reversed(source)):
                        carry,digit=divmod(a+b+carry,122);first.append(digit)
                    self.assertEqual(carry,0)
                    output=[];carry=1
                    for a,b in zip(first,reversed(first)):
                        carry,digit=divmod(a+b+carry,122);output.append(digit)
                    output.append(carry)
                    self.assertEqual([output[i]+output[-i-1] for i in range(44)],heads[(phase+1)%4])
                    self.assertEqual(sum(d*122**i for i,d in enumerate(output[44:-44])),expected)
                    checked+=1
        self.assertEqual(checked,248)

    def test_broad_literal_head_transport_for_both_digit_splits(self):
        heads=self.data['analysis']['necessary_rays'][0]['prefix_phase_words'];checked=0
        for phase in range(4):
            for c in range(122):
                expected=center_map(c,1,phase%2,broad=True)
                if expected is None:continue
                for extreme in (False,True):
                    low=[min(s,121) if extreme else max(s-121,0) for s in heads[phase]]
                    high=[s-d for s,d in zip(heads[phase],low)]
                    source=low+[c]+list(reversed(high));first=[];carry=0
                    for a,b in zip(source,reversed(source)):
                        carry,digit=divmod(a+b+carry,122);first.append(digit)
                    self.assertEqual(carry,0)
                    output=[];carry=1
                    for a,b in zip(first,reversed(first)):
                        carry,digit=divmod(a+b+carry,122);output.append(digit)
                    output.append(carry)
                    self.assertEqual([output[i]+output[-i-1] for i in range(44)],heads[(phase+1)%4])
                    self.assertEqual(sum(d*122**i for i,d in enumerate(output[44:-44])),expected)
                    checked+=1
        self.assertEqual(checked,488)

    def test_unsupported_infinite_seed_claim_rejected(self):
        data=deepcopy(self.data);data['infinite_finite_Q_seed_asserted']=True
        with self.assertRaises(AssertionError):validate(data,bindings=False,rebuild_graph=False)

    def test_unsupported_all_period_claim_rejected(self):
        data=deepcopy(self.data);data['all_temporal_periods_classified']=True
        with self.assertRaises(AssertionError):validate(data,bindings=False,rebuild_graph=False)


if __name__=='__main__':unittest.main()
