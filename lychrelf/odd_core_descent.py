"""Exact core inverse languages and descending blocks in bases three and five.

Complement coordinates turn a raw core map into prepend-zero, Z1, L0.
Every automaton retains an explicit finite center. Caps never prove emptiness.
"""
from collections import defaultdict,deque
from .plateau_backward_languages import determinize,minimize,CAP

def preadd(dfa,b,op,alpha,first_symbol=None):
 old,acc,start=dfa;A=b*b+b+1;rows=[defaultdict(set)];labels=[];ids={}
 def add(k):
  if k not in ids:
   ids[k]=len(rows);rows.append(defaultdict(set));labels.append(k)
   if len(rows)>CAP:raise RuntimeError(('product cap',len(rows)))
  return ids[k]
 starts={add((start,alpha,int(op=='L'),first_symbol is not None))}
 for q,c,d,first in labels:
  row=rows[ids[q,c,d,first]]
  for a in range(b):
   for z in range(b):
    if first and a+b*z != first_symbol:continue
    nc,lo=divmod(a+z+c,b)
    for nd in (0,1):
     hi=a+z+nd-b*d
     if not 0<=hi<b:continue
     t=old[q][lo+b*hi]
     if t>=0:row[a+b*z].add(add((t,nc,nd,False)))
  for n,x,s in [(0,0,b*b)]+[(1,x,b*b+1+x) for x in range(b)]:
   total=2*x+c
   if first:continue
   if total//b**n!=d:continue
   out=b*b if n==0 else b*b+1+total%b
   if old[q][out] in acc:row[s].add(0)
 out,sub=determinize(rows,{0},starts,A)
 return out,(len(rows),sub,len(out[0]))

def prezero(dfa,b):
 old,acc,start=dfa;A=b*b+b+1;labels=[(start,0)];ids={labels[0]:0};rows=[];accept=[]
 for q,k in labels:
  row=[]
  for a in range(A):
   if a<b*b:
    lo,hi=a%b,a//b;t=old[q][lo+b*k]
    if t<0:row.append(-1);continue
    key=(t,hi)
    if key not in ids:ids[key]=len(labels);labels.append(key)
    row.append(ids[key])
   else:
    word=[b*b+1+k] if a==b*b else [a-b*b-1+b*k,b*b]
    t=q
    for x in word:
     t=old[t][x]
     if t<0:break
    row.append(-2 if t in acc else -1)
  rows.append(row)
  if len(labels)>CAP:raise RuntimeError(('head cap',len(labels)))
 end=len(rows);rows=[[end if x==-2 else x for x in row] for row in rows];rows.append([-1]*A)
 return minimize(rows,{end}),len(rows)

def preG(dfa,b,last):
 a,c1=preadd(dfa,b,'L',0);a,c2=preadd(a,b,'Z',1,first_symbol=b-1-last);a,c3=prezero(a,b)
 return a,(c1,c2,c3,len(a[0]))

def restrict_last(dfa,b,last):
 rows,acc,start=dfa;rr=[list(x) for x in rows];q=len(rr);row=[-1]*(b*b+b+1)
 for h in range(b):row[last+b*h]=rows[start][last+b*h]
 row[b*b+1+last]=rows[start][b*b+1+last]
 rr.append(row)
 return minimize(rr,acc,q)

def unsafe(b,p):
 A=b*b+b+1;rr=[];end=p+1;tail=p
 for i in range(p):
  row=[tail]*(b*b)+[end]*(b+1);row[b-1]=i+1 if i<p-1 else -1;rr.append(row)
 rr.append([tail]*(b*b)+[end]*(b+1));rr.append([-1]*A)
 return rr,{end},0

def shortest(dfa,b):
 rr,acc,start=dfa;todo=deque([(start,[])]);seen={start}
 while todo:
  q,w=todo.popleft()
  if q in acc:
   t=w[-1];word=[] if t==b*b else [t-b*b-1]
   for s in w[-2::-1]:word=[s%b]+word+[s//b]
   v=sum(x*b**i for i,x in enumerate(word));n=len(word)
   return b**n-1-v,n
  for s,t in enumerate(rr[q]):
   if t>=0 and t not in seen:seen.add(t);todo.append((t,w+[s]))
 return None


def encoded(dfa):
    rows, accepting, start = dfa
    return {'rows': rows, 'accepting': sorted(accepting), 'start': start}


def complement(dfa):
    rows, accepting, start = dfa
    dead = len(rows)
    return ([tuple(t if t >= 0 else dead for t in row) for row in rows]
            + [(dead,)*len(rows[0])], set(range(dead+1))-accepting, start)


def guard_then_last(base, guards, low):
    size, tail, final = base*base+base+1, guards+1, guards+2
    rows = []
    for depth in range(guards):
        row = [-1]*size
        row[base-1] = depth+1
        rows.append(row)
    row = [-1]*size
    for high in range(base):
        row[low+base*high] = tail
    row[base*base+1+low] = final
    rows.append(row)
    rows.append([tail]*(base*base)+[final]*(base+1))
    rows.append([-1]*size)
    return rows, {final}, 0


def endpoints(dfa, base, low, highs):
    rows, accepting, start = dfa
    new = [list(row) for row in rows]
    row = [-1]*(base*base+base+1)
    for high in highs:
        row[low+base*high] = rows[start][low+base*high]
    if low in highs:
        row[base*base+1+low] = rows[start][base*base+1+low]
    new.append(row)
    return minimize(new, accepting, len(rows))


def inverse_core_stage(dfa, base, original_last):
    lower, lower_counts = preadd(dfa, base, 'L', 0)
    upper, upper_counts = preadd(lower, base, 'Z', 1, first_symbol=base-1-original_last)
    result, head_count = prezero(upper, base)
    return result, {'original_last_digit': original_last,
                   'lower_inverse': {'counts': lower_counts, 'automaton': encoded(lower)},
                   'upper_inverse': {'first_symbol': base-1-original_last,
                                     'counts': upper_counts, 'automaton': encoded(upper)},
                   'prepend_zero_inverse': {'unminimized_states': head_count,
                                           'automaton': encoded(result)}}


def guard_batch(base, kind, guards, itinerary):
    assert kind in ('fewer_guards', 'exact_five_then_one', 'image_endpoint_two_guards')
    current = (guard_then_last(base, guards, base-2) if kind == 'exact_five_then_one'
               else unsafe(base, guards))
    target, stages = encoded(current), []
    for last in itinerary:
        current, stage = inverse_core_stage(current, base, last)
        stages.append(stage)
    endpoint_filter = None
    if kind == 'image_endpoint_two_guards':
        q = (base+1)//2
        current = endpoints(current, base, base-1-q, (base-1-q, base-q))
        endpoint_filter = encoded(current)
    assert not current[1]
    return {'base': base, 'kind': kind, 'guards': guards,
            'reverse_source_itinerary': itinerary, 'target': target, 'stages': stages,
            'endpoint_filtered': endpoint_filter, 'final_language_empty': True}


def plateau_batch(base):
    from scripts.probe_plateau_forward_images import forward
    from .plateau_backward_languages import preimage
    from .plateau_boundary_termination import following, imageprefix
    from .binary_overflow_schedule import component_certificate
    universal = ([(0,)*(2*base-1)+(1,)*(base+1), (-1,)*(3*base)], {1}, 0)
    image, _ = forward(universal, base, 'Z', 1)
    image, _ = forward(image, base, 'F', 0)
    target, backward = complement(image), []
    for operation, alpha in (('F', 0), ('Z', 1)):
        target, counts = preimage(target, base, operation, alpha)
        backward.append({'operation': operation, 'alpha': alpha, 'counts': counts,
                         'automaton': encoded(target)})
    assert not target[1]
    rows, _, start = image
    def accepted_prefix(state, radius):
        q = start
        for depth in range(radius):
            symbol = state[0]//base**depth % base + state[1]//base**(radius-1-depth) % base
            q = rows[q][symbol]
            if q < 0:
                return False
        return True
    radius_limit = {3: 5, 5: 3}[base]
    previous, parent_edges, layers = [(0, 0)], {((0, 0), (0, 0))}, []
    for radius in range(1, radius_limit+1):
        modulus = base**(radius-1)
        states = sorted((low+a*modulus, high*base+z) for low, high in previous
                        for a in range(base) for z in range(base)
                        if imageprefix((low+a*modulus, high*base+z), radius, base)
                        and accepted_prefix((low+a*modulus, high*base+z), radius))
        assert len(states) <= 1000
        index = {state: i for i, state in enumerate(states)}
        edges = [(i, index[target]) for i, source in enumerate(states)
                 for target in sorted(following(source, radius, base))
                 if target in index and ((source[0] % modulus, source[1]//base),
                                         (target[0] % modulus, target[1]//base)) in parent_edges]
        components, ranks, retained, internal = component_certificate(len(states), edges)
        layers.append({'width': radius, 'states': states, 'edges': edges, 'components': components,
                       'component_ranks': ranks, 'maximum_component_rank': max(ranks, default=0),
                       'retained_indices': retained})
        if radius == radius_limit-1:
            previous = [states[i] for i in retained]
            parent_edges = {(states[i], states[j]) for i, j in internal}
        else:
            previous, parent_edges = states, {(states[i], states[j]) for i, j in edges}
    assert not layers[-1]['edges']
    before = layers[-2]
    assert len(before['retained_indices']) == 1
    bound = before['maximum_component_rank']
    assert bound == {3: 8, 5: 7}[base]
    return {'base': base, 'radial_output_superset': encoded(image),
            'radial_complement': encoded(complement(image)), 'radial_backward_stages': backward,
            'layers': layers, 'candidate_cap': 1000,
            'wide_image_minimum_width': 2*radius_limit+1, 'wide_image_step_bound': bound,
            'arbitrary_input_minimum_width': 2*radius_limit,
            'all_width_plateau_bound': bound+1}


def build_certificate():
    batches = [guard_batch(3, 'fewer_guards', 3, [2, 1]),
               guard_batch(3, 'fewer_guards', 5, [2, 1, 1]),
               guard_batch(3, 'fewer_guards', 6, [2, 1, 1, 1, 1]),
               guard_batch(5, 'fewer_guards', 3, [3, 2]),
               guard_batch(5, 'fewer_guards', 5, [3, 2, 1, 1, 1]),
               guard_batch(5, 'exact_five_then_one', 5, [3, 2, 1, 1])]
    for base in (3, 5):
        target = unsafe(base, 2)
        result, stage = inverse_core_stage(target, base, (base+1)//2)
        q = (base+1)//2
        filtered = endpoints(result, base, base-1-q, (base-1-q, base-q))
        assert not filtered[1]
        batches.append({'base': base, 'kind': 'image_endpoint_two_guards', 'guards': 2,
                        'reverse_source_itinerary': [q], 'target': encoded(target), 'stages': [stage],
                        'endpoint_filtered': encoded(filtered), 'final_language_empty': True})
    return {'schema': 'odd-core-descent-v1', 'state_cap': CAP,
            'plateau_batches': [plateau_batch(3), plateau_batch(5)], 'guard_batches': batches,
            'normalized_core_termination_bases': [3, 5],
            'successful_step_bounds': {'3': '11*(initial_width+1)', '5': '13*(initial_width+1)'},
            'ordinary_reverse_add_termination_asserted': False,
            'new_ordinary_lychrel_family_asserted': False}
