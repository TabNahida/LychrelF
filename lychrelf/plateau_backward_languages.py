"""Exact radial-sum preimages for the physical last-digit-one plateau.

Every accepted encoding has an explicit finite center. State-cap failures
are incomplete results, never evidence of an empty language.
"""
from collections import defaultdict, deque
CAP=20000

def minimize(rows,accept,start=0):
    size=len(rows[0]);back=[set() for _ in rows]
    for i,row in enumerate(rows):
        for t in row:
            if t>=0:back[t].add(i)
    good=set(accept);queue=list(good)
    while queue:
        for s in back[queue.pop()]:
            if s not in good:good.add(s);queue.append(s)
    if start not in good:return ([(-1,)*size],set(),0)
    ids={s:i for i,s in enumerate(sorted(good))}
    rr=[tuple(ids.get(t,-1) for t in rows[s]) for s in sorted(good)]
    aa={ids[s] for s in accept};groups=[int(i in aa) for i in range(len(rr))]
    while True:
        mapping={};ng=[]
        for i,row in enumerate(rr):
            sig=(i in aa,tuple(groups[t] if t>=0 else -1 for t in row))
            ng.append(mapping.setdefault(sig,len(mapping)))
        if ng==groups:break
        groups=ng
    out=[None]*len(mapping)
    for i,row in enumerate(rr):out[groups[i]]=tuple(groups[t] if t>=0 else -1 for t in row)
    return out,{groups[s] for s in aa},groups[ids[start]]

def determinize(rows,accept,starts,size):
    subsets=[frozenset(starts)];index={subsets[0]:0};out=[];aa=set()
    for sub in subsets:
        if sub & accept:aa.add(len(out))
        rr=[]
        for a in range(size):
            target=frozenset(t for s in sub for t in rows[s].get(a,()))
            if not target:rr.append(-1);continue
            if target not in index:
                if len(subsets)>=CAP:raise RuntimeError(('subset cap',len(rows),len(subsets)))
                index[target]=len(subsets);subsets.append(target)
            rr.append(index[target])
        out.append(tuple(rr))
    return minimize(out,aa),len(out)

def bad(b):
    rows=[[-1]*(3*b) for _ in range(3)]
    for s in range(2*b-1):
        rows[0][s]=-1 if s<b-1 else 0 if s==b-1 else 1
        rows[1][s]=1
    rows[0][2*b-1]=2
    rows[1][2*b-1]=2
    for x in range(b):
        rows[0][2*b+x]=2 if 2*x>=b-1 else -1
        rows[1][2*b+x]=2
    return rows,{2},0

def preimage(dfa,b,op,alpha):
    """Invert Z_alpha or F_alpha, including both possible overflow carries."""
    if type(b) is not int or b < 3 or op not in ('F', 'Z') or alpha not in (0, 1):
        raise ValueError('base >=3, operation F/Z, and carry bit required')
    old,accept,start=dfa;grows=op=='F'
    rows=[defaultdict(set)];keys=[];index={}
    def add(key):
        if key not in index:
            index[key]=len(rows);rows.append(defaultdict(set));keys.append(key)
            if len(rows)>CAP:raise RuntimeError(('product cap',len(rows),0))
        return index[key]
    starts={add((start,alpha,h,h if grows else 0)) for h in ((0,1) if grows else (0,))}
    def accepts(q,word):
        for symbol in word:
            q=old[q][symbol]
            if q<0:return False
        return q in accept
    for q,c,d,k in keys:
        row=rows[index[q,c,d,k]]
        for s in range(2*b-1):
            nc,lo=divmod(s+c,b)
            for nd in (0,1):
                hi=s+nd-b*d
                if not 0<=hi<b:continue
                following=old[q][lo+(k if grows else hi)]
                if following>=0:row[s].add(add((following,nc,nd,hi if grows else 0)))
        for n,x,sym in [(0,0,2*b-1)]+[(1,x,2*b+x) for x in range(b)]:
            total=2*x+c
            if total//(b**n)!=d:continue
            v=total%(b**n)+(k*b**n if grows else 0);width=n+grows
            word=([2*b-1] if width==0 else [2*b+v] if width==1 else [v%b+v//b,2*b-1])
            if accepts(q,word):row[sym].add(0)
    reduced,subsets=determinize(rows,{0},starts,3*b)
    return reduced,{'nfa':len(rows),'subset':subsets,'reduced':len(reduced[0])}

def shortest(dfa,b):
    rows,acc,start=dfa;todo=deque([(start,[])]);seen={start}
    while todo:
        q,path=todo.popleft()
        if q in acc:return path
        for sym,t in enumerate(rows[q]):
            if t>=0 and t not in seen:seen.add(t);todo.append((t,path+[sym]))
    return None


def six_state_detector(base):
    """The all-base six-state language F_0^{-1}(next Z_1 exit)."""
    if type(base) is not int or base < 3:
        raise ValueError('an integer base >=3 is required')
    b = base
    # States B,C,D,E,T,A: four residual carry sets, all tails, acceptance.
    rows = [[-1]*(3*b) for _ in range(6)]
    for pair in range(2*b-1):
        rows[0][pair] = 1 if pair == b-1 else 2 if pair == 2*b-2 else -1
        rows[1][pair] = 0 if pair == 0 else 4
        rows[2][pair] = 0 if pair == 0 else 3 if pair == b-1 else 4
        rows[3][pair] = 2 if pair == 2*b-2 else -1
        rows[4][pair] = 4
    for symbol in range(2*b-1, 3*b):
        for state in (1, 2, 4):
            rows[state][symbol] = 5
    rows[0][3*b-1] = rows[3][3*b-1] = 5
    if b % 2:
        rows[0][2*b+(b-1)//2] = 5
    return rows, {5}, 0


def encode(value, width, base):
    if (type(base) is not int or base < 3 or type(width) is not int or width < 0
            or type(value) is not int or not 0 <= value < base**width):
        raise ValueError('a valid fixed-width word in base >=3 is required')
    digits = []
    for _ in range(width):
        value, digit = divmod(value, base)
        digits.append(digit)
    word = [digits[i]+digits[-1-i] for i in range(width//2)]
    word.append(2*base+digits[width//2] if width % 2 else 2*base-1)
    return word


def accepts(dfa, word):
    rows, accepting, state = dfa
    for symbol in word:
        state = rows[state][symbol]
        if state < 0:
            return False
    return state in accepting


def realize(word, base):
    """Choose one fixed-width digit representative of a radial encoding."""
    if not word or any(not 0 <= s < 2*base-1 for s in word[:-1]):
        raise ValueError('pair sums followed by one center are required')
    tail = word[-1]
    if tail == 2*base-1:
        digits = []
    elif 2*base <= tail < 3*base:
        digits = [tail-2*base]
    else:
        raise ValueError('invalid finite center')
    for pair in reversed(word[:-1]):
        low = min(pair, base-1)
        digits = [low]+digits+[pair-low]
    return sum(digit*base**i for i, digit in enumerate(digits)), len(digits)


def ambiguity_pair(base, depth):
    """Equal outer pairs, one plateau continuation each, opposite next decisions."""
    if type(base) is not int or base < 3 or type(depth) is not int or depth < 0:
        raise ValueError('base >=3 and a nonnegative critical depth are required')
    outer = [base//2-1]+[base-1]*depth
    return [realize(outer+[2*base+x], base) for x in (0, (base+1)//2)]


def encoded(dfa):
    rows, accepting, start = dfa
    return {'rows': rows, 'accepting': sorted(accepting), 'start': start}
