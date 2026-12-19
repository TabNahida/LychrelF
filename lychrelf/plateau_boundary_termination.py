"""Necessary plateau boundary graphs with exact partial-image prefix filtering.

The carry relation deliberately allows independent interior carries. Empty
recurrent refinements prove finite bounds; surviving cycles prove no orbit.
"""
from .binary_overflow_schedule import component_certificate
from functools import lru_cache

@lru_cache(maxsize=None)
def reverse(x,r,b):
 out=0
 for _ in range(r):out=out*b+x%b;x//=b
 return out

def following(state,r,b):
 """All relaxed output boundaries of Z1 F0 at radius r."""
 a,z=state;C=b**r
 low=(a+reverse(z,r,b)+1)%C
 out=[]
 for c in (0,1):
  high=z+reverse(a,r,b)+c
  if high>=C:continue
  newlow=(low+reverse(high,r,b))%C
  for d in (0,1):
   newhigh=(high+reverse(low,r,b)+d)//b
   out.append((newlow,newhigh))
 return set(out)

def imageprefix(state,r,b):
 """Necessary F0 image prefix; output width must be at least 2r+1."""
 low,high=state
 states={(0,0,0),(0,1,1)}
 for j in range(r):
  a=low//b**j%b;z=high//b**(r-1-j)%b
  out=set()
  for c,d,k in states:
   if z!=k:continue
   for nc in (0,1):
    s=a-c+b*nc
    if not 0<=s<=2*b-2:continue
    for nd in (0,1):
     h=s+nd-b*d
     if 0<=h<b:out.add((nc,nd,h))
  states=out
  if not states:return False
 return True


def bounds(layers,b):
 child=None
 for layer in reversed(layers):
  components=layer['components'];member={v:i for i,part in enumerate(components) for v in part}
  cyclic={member[v] for v in layer['retained_indices']};costs=[0]*len(components);parents=[]
  if child is not None:
   idx={s:i for i,s in enumerate(layer['states'])};C=b**layer['width']
   for component,distance in zip(child['components'],child['component_distances']):
    ps={member[idx[child['states'][v][0]%C,child['states'][v][1]//b]] for v in component}
    assert len(ps)==1
    parent=ps.pop();assert parent in cyclic
    parents.append(parent);costs[parent]=max(costs[parent],distance)
  out=[set() for _ in components]
  for a,z in layer['edges']:
   x,y=member[a],member[z]
   if x!=y:out[x].add(y)
  distances=costs.copy()
  for x in sorted(range(len(components)),key=lambda i:layer['component_ranks'][i]):
   for y in out[x]:distances[y]=max(distances[y],distances[x]+1+costs[y])
  layer.update(child_component_parents=parents,component_costs=costs,component_distances=distances,supported_path_bound=max(distances,default=0));child=layer
 return layers[0]['supported_path_bound']


def build_batch(base, maximum_radius=16, candidate_cap=1000):
    if (type(base) is not int or base < 3 or type(maximum_radius) is not int
            or maximum_radius < 1 or type(candidate_cap) is not int or candidate_cap < 1):
        raise ValueError('base >=3 and positive resource limits required')
    previous, parent_edges, layers = [(0, 0)], {((0, 0), (0, 0))}, []
    result = {'base': base, 'maximum_radius': maximum_radius,
              'candidate_cap': candidate_cap, 'layers': layers}
    for radius in range(1, maximum_radius+1):
        modulus = base**(radius-1)
        raw_count = len(previous)*base*base
        states = sorted((low+a*modulus, high*base+z)
                        for low, high in previous for a in range(base) for z in range(base)
                        if imageprefix((low+a*modulus, high*base+z), radius, base))
        if len(states) > candidate_cap:
            return {**result, 'status': 'candidate_cap_incomplete',
                    'frontier': {'radius': radius, 'raw_lifts': raw_count,
                                 'admitted_candidates': len(states)}}
        index = {state: i for i, state in enumerate(states)}
        edges = [(i, index[target]) for i, source in enumerate(states)
                 for target in sorted(following(source, radius, base))
                 if target in index and ((source[0] % modulus, source[1]//base),
                                         (target[0] % modulus, target[1]//base)) in parent_edges]
        components, ranks, retained, internal = component_certificate(len(states), edges)
        layers.append({'width': radius, 'raw_lift_count': raw_count, 'states': states,
                       'edges': edges, 'components': components, 'component_ranks': ranks,
                       'maximum_component_rank': max(ranks, default=0),
                       'retained_indices': retained})
        previous = [states[i] for i in retained]
        parent_edges = {(states[i], states[j]) for i, j in internal}
        if not previous:
            bound = bounds(layers, base)
            return {**result, 'status': 'empty_recurrent_core', 'frontier': None,
                    'wide_image_minimum_width': 2*radius+1,
                    'wide_image_step_bound': bound,
                    'arbitrary_input_minimum_width': 2*radius,
                    'wide_arbitrary_step_bound': bound+1,
                    'coarse_all_width_step_bound': bound+2*radius}
    return {**result, 'status': 'radius_cap_incomplete',
            'frontier': {'radius': maximum_radius+1}}


def direct_plateau(value, width, base):
    """One actual continuation, or None at the next plateau exit."""
    total = value+reverse(value, width, base)+1
    if total >= base**width:
        return None
    return total+reverse(total, width, base), width+1
