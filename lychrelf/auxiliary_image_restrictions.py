"""Exact radial image language for the auxiliary retained-width map Q.

Q(c,m)=(s+R_m(s)+1,m+1), where s=c+R_m(c)<b**m.
This recognizes existence of a literal preimage for some legal digit split
of a radial target. It makes no statement about ordinary Lychrel numbers.
The complete derivation is in docs/auxiliary-image-restrictions.md.
"""
from functools import lru_cache
from itertools import product

def inverse_pair(b,lo,hi,state):
 alpha,beta,a,c=state
 D=hi-lo+alpha+b*beta
 ap,bp=divmod(D,b)
 if ap not in (0,1) or bp not in (0,1):return ()
 S=lo-alpha+b*ap
 if not 0<=S<=2*b-2:return ()
 answers=[]
 for aa,cc in product((0,1),repeat=2):
  delta=cc+b*aa-a-b*c # s_hi - s_lo
  if (S-delta)%2:continue
  sl,sh=(S-delta)//2,(S+delta)//2
  T=sl-a+b*aa
  if not(0<=sl<b and 0<=sh<b and 0<=T<=2*b-2):continue
  answers.append(((ap,bp,aa,cc),T))
 return tuple(answers)

@lru_cache(None)
def radial_step(b,state,symbol):
 if state is None:
  return frozenset((1,top,0,0,symbol-top) for top in (0,1) if 0<=symbol-top<b)
 alpha,beta,a,c,pending=state
 ans=set()
 for low in range(max(0,symbol-b+1),min(b-1,symbol)+1):
  high=symbol-low
  for st,T in inverse_pair(b,pending,high,(alpha,beta,a,c)):
   ans.add(st+(low,))
 return frozenset(ans)

def center(b,state,mid):
 if state is None:return mid==1
 alpha,beta,a,c,pending=state
 if mid is not None:
  return any(ap==bp and aa==cc for (ap,bp,aa,cc),T in inverse_pair(b,pending,mid,(alpha,beta,a,c)))
 d=pending-alpha+b*beta
 if d%2:return False
 s=d//2
 if not 0<=s<b:return False
 h=s-a+b*c
 return h%2==0 and 0<=h<=2*b-2

def all_prefix_states(b,word,states=None):
 states={None} if states is None else states
 for p in word:states={t for s in states for t in radial_step(b,s,p)}
 return frozenset(states)



def residual_dfa(base=19, padding=(16, 23, 9)):
    """Determinize all reachable residual-image states after one padding block."""
    initial = all_prefix_states(base, padding)
    states = [initial]
    indices = {initial: 0}
    transitions = []
    for state in states:
        row = []
        for symbol in range(2*base-1):
            following = all_prefix_states(base, (symbol,), state)
            if following not in indices:
                indices[following] = len(states)
                states.append(following)
            row.append(indices[following])
        transitions.append(row)
    return {
        'base': base, 'padding': list(padding), 'initial': 0,
        'states': [[list(s) for s in sorted(state)] for state in states],
        'transitions': transitions,
        'even_accepting': [any(center(base, s, None) for s in state) for state in states],
        'odd_centers': [[d for d in range(base) if any(center(base, s, d) for s in state)]
                        for state in states],
    }


def residual_counts(dfa, maximum_width):
    """Count every accepted radial word via the complete deterministic graph."""
    counts = {dfa['initial']: 1}
    result = []
    base = dfa['base']
    for pairs in range(maximum_width//2+1):
        for parity in (0, 1):
            width = 2*pairs+parity
            if width > maximum_width:
                continue
            accepted = sum(count*(len(dfa['odd_centers'][state]) if parity
                                  else dfa['even_accepting'][state])
                           for state, count in counts.items())
            result.append({'width': width, 'accepted': accepted,
                           'all_radial_centers': (2*base-1)**pairs*base**parity})
        following = {}
        for state, count in counts.items():
            for target in dfa['transitions'][state]:
                following[target] = following.get(target, 0)+count
        counts = following
    return result


def accepted_radial_codes(dfa, width):
    """Enumerate only cycle-eligible residuals; this does not enumerate all edges."""
    radix = 2*dfa['base']-1
    pairs, parity = divmod(width, 2)
    @lru_cache(None)
    def possible(state, remaining):
        if remaining == 0:
            return bool(dfa['odd_centers'][state]) if parity else dfa['even_accepting'][state]
        return any(possible(target, remaining-1) for target in dfa['transitions'][state])
    def visit(state, depth, code, place):
        if depth == pairs:
            if parity:
                for middle in dfa['odd_centers'][state]:
                    yield code+place*middle
            elif dfa['even_accepting'][state]:
                yield code
            return
        for symbol, target in enumerate(dfa['transitions'][state]):
            if possible(target, pairs-depth-1):
                yield from visit(target, depth+1, code+place*symbol, place*radix)
    yield from visit(dfa['initial'], 0, 0, 1)
