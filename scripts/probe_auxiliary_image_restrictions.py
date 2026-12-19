#!/usr/bin/env python3
"""Compare the exact Q image language with literal arithmetic and export its DFA."""
from hashlib import sha256
import gzip
import json
from pathlib import Path
import sys
ROOT=Path(__file__).resolve().parents[1]
sys.path.insert(0,str(ROOT))
from lychrelf.auxiliary_image_restrictions import (
    all_prefix_states, center, residual_dfa, residual_counts, accepted_radial_codes,
)


def reverse(value,width,base):
    result=0
    for _ in range(width):
        value,digit=divmod(value,base)
        result=base*result+digit
    return result


def decode(code,width,base):
    word=[0]*width
    for i in range(width//2):
        code,symbol=divmod(code,2*base-1)
        word[i]=min(symbol,base-1)
        word[-i-1]=symbol-word[i]
    if width%2:
        word[width//2]=code
    return sum(digit*base**i for i,digit in enumerate(word))


def radial(value,width,base):
    word=[]
    for _ in range(width):
        value,digit=divmod(value,base)
        word.append(digit)
    return tuple(word[i]+word[-i-1] for i in range(width//2)),word[width//2] if width%2 else None


def literal_image_controls():
    rows=[]
    for base in (2,3,4,5,19):
        for width in range(1,6):
            inputs=(2*base-1)**((width-1)//2)*base**((width-1)%2)
            image=set()
            for code in range(inputs):
                value=decode(code,width-1,base)
                first=value+reverse(value,width-1,base)
                if first<base**(width-1):
                    output=first+reverse(first,width-1,base)+1
                    image.add(radial(output,width,base))
            targets=(2*base-1)**(width//2)*base**(width%2)
            predicted=set()
            for code in range(targets):
                pairs,middle=radial(decode(code,width,base),width,base)
                if any(center(base,state,middle) for state in all_prefix_states(base,pairs)):
                    predicted.add((pairs,middle))
            assert predicted==image,(base,width)
            rows.append({'base':base,'target_width':width,'source_radial_inputs':inputs,
                         'all_radial_targets_checked':targets,'radial_image_targets':len(image)})
    return rows


def main():
    S=(16,23,9)
    expected=frozenset(((0,0,1,0,1),(0,1,1,0,0),(1,0,1,0,2),(1,1,1,0,1)))
    assert all_prefix_states(19,S)==expected
    assert all_prefix_states(19,S,expected)==expected
    graph=residual_dfa()
    assert len(graph['states'])==793
    counts=residual_counts(graph,33)
    # Check the efficient accepted-only enumeration against all small targets.
    for width in range(9):
        codes=list(accepted_radial_codes(graph,width))
        assert len(codes)==len(set(codes))==counts[width]['accepted']
        for code in codes:
            pairs,middle=radial(decode(code,width,19),width,19)
            assert any(center(19,state,middle) for state in all_prefix_states(19,pairs,expected))
    growth_path='results/nineteen_center_padding_certificate.json.gz'
    growth=json.loads(gzip.decompress((ROOT/growth_path).read_bytes()))['growth_search']['rows']
    growth_controls=[]
    for row in growth:
        width=row['width']
        def eligible(code):
            pairs,middle=radial(decode(code,width,19),width,19)
            return any(center(19,state,middle) for state in all_prefix_states(19,pairs,expected))
        eligible_sources=sum(eligible(source) for source,target in row['edge_pairs'])
        assert all(eligible(target) for source,target in row['edge_pairs'])
        growth_controls.append({'width':width,'all_growth_edges':row['edges'],
                                'eligible_sources':eligible_sources,'eligible_targets':row['edges']})
    for width in range(129):
        value=(4**width-1)//3
        first=value+reverse(value,width,4)
        assert first<4**width and first==2*value
        assert first+reverse(first,width,4)+1==(4**(width+1)-1)//3
    controls=literal_image_controls()
    sources=['docs/auxiliary-image-restrictions.md','lychrelf/auxiliary_image_restrictions.py',
             'scripts/probe_auxiliary_image_restrictions.py',
             'scripts/validate_auxiliary_image_restrictions.py',
             'tests/test_auxiliary_image_restrictions.py',growth_path]
    report={'schema':'auxiliary-image-restrictions-v1','status':'exact_language_controls_passed',
            'image_definition':'exists a literal Q predecessor for at least one target digit split',
            'base19_padding':list(S),'base19_stationary_image_states':[list(s) for s in sorted(expected)],
            'all_positive_padding_counts_have_same_residual_language':True,
            'residual_dfa_states':len(graph['states']),'residual_counts':counts,
            'literal_image_controls':controls,
            'literal_image_source_inputs':sum(r['source_radial_inputs'] for r in controls),
            'literal_image_targets_checked':sum(r['all_radial_targets_checked'] for r in controls),
            'six_map_edge_image_controls':growth_controls,
            'base4_all_ones_infinite_Q_orbit_proved':True,
            'base4_finite_all_ones_controls':129,
            'ordinary_lychrel_existence_asserted':False,
            'universal_Q_termination_asserted':False,
            'finite_samples_used_as_all_width_proof':False,
            'source_hashes':{p:sha256((ROOT/p).read_bytes()).hexdigest() for p in sources}}
    graph_path='results/auxiliary_image_residual_dfa.json.gz'
    (ROOT/graph_path).write_bytes(gzip.compress((json.dumps(graph,separators=(',',':'))+'\n').encode(),mtime=0))
    report['residual_dfa_artifact']=graph_path
    report['residual_dfa_artifact_sha256']=sha256((ROOT/graph_path).read_bytes()).hexdigest()
    (ROOT/'results/auxiliary_image_restrictions.json').write_text(json.dumps(report,indent=2)+'\n')
    print(json.dumps({k:report[k] for k in ('status','residual_dfa_states','literal_image_source_inputs',
                                          'literal_image_targets_checked','base4_all_ones_infinite_Q_orbit_proved')}))


if __name__=='__main__':
    main()
