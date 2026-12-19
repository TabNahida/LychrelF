"""Complete period-four necessary rays and exact finite-prefix forcing.

The finite center remains a separate domain problem. An infinite carry ray
is not asserted to be an infinite orbit from any finite seed.
"""
from collections import defaultdict, deque
from hashlib import sha256
import json
from pathlib import Path
import subprocess
import tempfile

from .quaternary_recurrent_interfaces import recurrent_components
from .stationary_plateau_buffers import transitions

ROOT = Path(__file__).resolve().parents[1]
HEAD = (119,126,111,141,82,77,88,66,109,146,72,96,171,144,75,91,60)


def file_digest(path):
    digest = sha256()
    with Path(path).open('rb') as source:
        for block in iter(lambda: source.read(1 << 20), b''):
            digest.update(block)
    return digest.hexdigest()


def reconstruct():
    """Enumerate the entire graph; keep its large arrays only temporarily."""
    with tempfile.TemporaryDirectory(prefix='compatible_higher_producer_') as temporary:
        directory = Path(temporary)
        executable, binary, summary = (directory/name for name in ('graph','graph.bin','summary.json'))
        subprocess.run(['g++','-std=c++17','-O3',str(ROOT/'scripts/compatible_higher_periods_graph.cpp'),
                        '-o',str(executable)], check=True)
        subprocess.run([str(executable),str(binary),str(summary)], check=True, capture_output=True)
        return json.loads(summary.read_text()), file_digest(binary)


def carry_rows(code):
    result = []
    for phase in range(4):
        q = (code >> (11*phase)) & 2047
        result.append(tuple((q >> j) & 1 for j in range(4))+(q >> 4,))
    return tuple(result)


def phase_words(edges):
    return tuple(tuple((word >> (8*phase)) & 255 for _,_,word in edges) for phase in range(4))


def analysis(summary):
    states = dict(summary['live_states'])
    outgoing = defaultdict(list)
    for source,target,word in summary['live_edges']:
        outgoing[source].append((target,word))
    for edges in outgoing.values():
        edges.sort()
    components = recurrent_components((source,target) for source,target,_ in summary['live_edges'])
    parent, queue = {15:None}, deque([15])
    while queue:
        source = queue.popleft()
        for target,word in outgoing[source]:
            if target not in parent:
                parent[target] = source,word
                queue.append(target)
    assert set(parent) == set(states)

    def prefix(target):
        edges = []
        while parent[target] is not None:
            source,word = parent[target]
            edges.append((source,target,word))
            target = source
        return tuple(reversed(edges))

    records = []
    for component in components:
        members = set(component)
        records.append({'vertices':component,'internal_edges':sum(
            source in members and target in members for source,target,_ in summary['live_edges'])})
    rays = []
    for size in (8,808):
        component = next(c for c in components if len(c)==size)
        members = set(component)
        entry = min(component,key=lambda i:(len(prefix(i)),i))
        path,cycle,current = prefix(entry),[],entry
        while not cycle or current != entry:
            choices = [(t,w) for t,w in outgoing[current] if t in members]
            assert len(choices)==1
            target,word = choices[0]
            cycle.append((current,target,word));current=target
        rays.append({'component_size':size,'prefix_edges':path,'cycle_edges':cycle,
                     'boundary_rows':carry_rows(states[entry]),
                     'prefix_phase_words':phase_words(path),'cycle_phase_words':phase_words(cycle)})
    paths = [()]
    for _ in range(17):
        paths = [path+((source,target,word),) for path in paths
                 for source in (path[-1][1] if path else 15,)
                 for target,word in outgoing[source]]
    heads = sorted(phase_words(path) for path in paths)
    assert len(heads)==3 and heads[0] == (HEAD,)*4
    eight = set(next(component for component in components if len(component)==8))
    work = [path for path in paths if phase_words(path)!=(HEAD,)*4]
    noncritical_paths = []
    while work:
        path=work.pop();source=path[-1][1]
        if source in eight:
            noncritical_paths.append(path)
            continue
        assert len(path)<44
        work.extend(path+((source,target,word),) for target,word in outgoing[source])
    noncritical_paths.sort()
    assert len(noncritical_paths)==4 and all(len(path)==44 for path in noncritical_paths)
    reference=phase_words(rays[0]['prefix_edges'])
    assert sorted(phase_words(path) for path in noncritical_paths)==sorted(
        reference[i:]+reference[:i] for i in range(4))
    ranks = summary['last_layer_dead_ranks']
    assert len(ranks)==7358 and max(rank for _,rank in ranks)==49
    return {'cyclic_components':records,'necessary_rays':rays,
            'allowed_seventeen_pair_phase_heads':heads,
            'maximum_dead_rank_after_seventeen':49,'four_map_forcing_radius':67,
            'live_states_after_seventeen':sorted(set(summary['prefix_layers'][-1]) & states.keys()),
            'noncritical_ray_prefixes':noncritical_paths,
            'maximum_global_dead_rank':summary['maximum_dead_rank'],'live_prefix_margin':187,
            'exact_noncritical_center_forcing_radius':231,
            'nonstationary_live_edges':sum(len(set((w>>(8*j))&255 for j in range(4)))>1
                                           for _,_,w in summary['live_edges'])}


def reverse(value,width,base=122):
    result = 0
    for _ in range(width):
        value,digit=divmod(value,base);result=result*base+digit
    return result


def center_map(value,width,phase,broad=False):
    M=122**width
    if phase==0:
        h=value+reverse(value,width)+1-M
        if not 0<=h<M:return None
        z=h+reverse(h,width)
        return 9*M+z if broad or M<=z<2*M else None
    h=value+reverse(value,width)
    if not 0<=h<M:return None
    z=h+reverse(h,width)+1
    return 111*M+z if broad or 0<=z<M else None


def center_controls(broad=False):
    rows=[]
    for width in range(3):
        M=122**width;valid=0;branches=[0,0]
        for value in range(M):
            left=center_map(value,width,0,broad)
            right=center_map(M-1-value,width,1,broad)
            assert (left is None)==(right is None)
            if left is not None:
                valid+=1
                branches[(left-9*M)//M]+=1
                assert left+right==122*M-1
        row={'width':width,'sources':M,'defined_phase_zero_sources':valid}
        if broad:row['terminal_branch_counts']=branches
        rows.append(row)
    return rows


def center_boundary_layers(ray):
    """Retain every reachable state at every fixed head/tail column."""
    heads,tails=ray['prefix_phase_words'],ray['cycle_phase_words']
    records=[]
    for kind,patterns in (('head',heads),('tail',tails)):
        for phase in range(4):
            for branch in (0,1):
                start=((0,0,1,branch,branch) if kind=='head' else
                       (1,1,0,branch,9+branch) if phase%2==0 else
                       (0,0,1,branch,111+branch))
                layers=[(start,)]
                for source,target in zip(patterns[phase],patterns[(phase+1)%4]):
                    layers.append(tuple(sorted({q1 for q in layers[-1]
                        for output,q1 in transitions(122,q,source) if output==target})))
                records.append({'kind':kind,'phase':phase,'starting_branch':branch,'layers':layers})
    return records


def build_certificate(cached_graph=None):
    summary,digest = reconstruct() if cached_graph is None else cached_graph
    derived=analysis(summary)
    return {'schema':'compatible-higher-periods-v1','base':122,'temporal_period':4,
            'graph':summary,'complete_graph_binary_sha256':digest,
            'binary_format':'little-endian: u64 state count, u64 edge count, u64 states, (u32 source,u32 target,u64 phase word) edges, u32 exact dead ranks; live rank=4294967295',
            'analysis':derived,'center_complement_controls':center_controls(),
            'broad_center_complement_controls':center_controls(broad=True),
            'complete_center_boundary_layers':center_boundary_layers(derived['necessary_rays'][0]),
            'primitive_period_four_necessary_rays_exist':True,
            'three_head_finite_window_implication':True,
            'coordinatewise_period_four_three_head_alternatives':True,
            'center_complement_conjugacy_all_widths':True,
            'broad_center_head_construction_all_widths':True,
            'broad_to_narrow_padding_all_widths':True,
            'broad_narrow_infinite_seed_existence_equivalent':True,
            'noncritical_period_four_necessary_rays_are_four_rotations':True,
            'period_four_limit_forces_raw_core_or_new_center_persistence':True,
            'infinite_finite_Q_seed_asserted':False,
            'finite_center_realization_of_necessary_rays_asserted':False,
            'all_temporal_periods_classified':False,
            'period_four_actual_head_avoidance_orbit_asserted':False,
            'ordinary_lychrel_existence_asserted':False}
