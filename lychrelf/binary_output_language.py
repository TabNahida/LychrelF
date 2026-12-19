"""Exact paired-digit image automata and output-constrained preimage proofs.

Every word includes an explicit finite-center terminator. State-budget
failures are diagnostic results, never completeness claims.
"""
from collections import defaultdict
from functools import lru_cache
import hashlib
import json

from .binary_short_padding import TemporalGraph, pack, reverse

CAP = 100000


class StateLimit(RuntimeError):
    def __init__(self, stage, product_states, subset_states):
        self.data = {"status": stage, "product_states": product_states, "subset_states": subset_states, "complete": False}
        super().__init__(self.data)

def minimize(rows,accept,start=0):
 # Remove all states that cannot reach a terminal acceptance.
 reverse=[[] for _ in rows]
 for i,row in enumerate(rows):
  for t in row:
   if t>=0:reverse[t].append(i)
 good=set(accept);queue=list(good)
 while queue:
  for s in reverse[queue.pop()]:
   if s not in good:good.add(s);queue.append(s)
 if start not in good:return ([(-1,)*7],set(),0)
 ids={s:i for i,s in enumerate(sorted(good))};rr=[tuple(ids[t] if t in ids else -1 for t in rows[s]) for s in sorted(good)]
 aa={ids[s] for s in accept}; ss=ids[start]
 groups=[int(i in aa) for i in range(len(rr))]
 while True:
  mapping={};ng=[]
  for i,row in enumerate(rr):
   sig=(i in aa,tuple(groups[t] if t>=0 else -1 for t in row))
   ng.append(mapping.setdefault(sig,len(mapping)))
  if ng==groups:break
  groups=ng
 out=[None]*len(mapping)
 for i,row in enumerate(rr):out[groups[i]]=tuple(groups[t] if t>=0 else -1 for t in row)
 return out,{groups[s] for s in aa},groups[ss]

def determinize(rows,accept,starts):
 subsets=[frozenset(starts)];index={subsets[0]:0};out=[];aa=set()
 for sub in subsets:
  if sub & accept:aa.add(len(out))
  rr=[]
  for a in range(7):
   target=frozenset(t for s in sub for t in rows[s].get(a,()))
   if not target:rr.append(-1);continue
   if target not in index:
    if len(subsets)>=CAP:raise StateLimit('subset_state_cap', len(rows), len(subsets))
    index[target]=len(subsets);subsets.append(target)
   rr.append(index[target])
  out.append(tuple(rr))
 return minimize(out,aa),len(out)

def transform(dfa,op,alpha):
 old,accept,start=dfa
 grows=op in ('F','P','R')
 high=(0,1) if op=='F' else (int(op in ('L','R')),)
 rows=[defaultdict(set),defaultdict(set)];acc=0;endempty=1
 rows[endempty][4].add(acc)
 keys=[];index={}
 def add(s):
  if s not in index:
   index[s]=len(rows);rows.append(defaultdict(set));keys.append(s)
   if len(rows)>CAP:raise StateLimit('product_state_cap', len(rows), 0)
  return index[s]
 starts={add((start,alpha,h,h if op=='F' else int(op=='P'))) for h in high}
 for s in keys:
  q,c,d,k=s;i=index[s]
  for letter in range(4):
   target=old[q][letter]
   if target<0:continue
   a,z=letter&1,letter>>1
   total=a+z+c;nc,lo=divmod(total,2)
   for nd in (0,1):
    hi=a+z+nd-2*d
    if hi not in (0,1):continue
    sym=lo+2*(k if grows else hi)
    rows[i][sym].add(add((target,nc,nd,hi if grows else 0)))
  for n,x,sym in ((0,0,4),(1,0,5),(1,1,6)):
   term=old[q][sym]
   if term not in accept:continue
   total=2*x+c
   if total>>n!=d:continue
   value=total%(1<<n)+(k<<n if grows else 0);width=n+grows
   if width==0:rows[i][4].add(acc)
   elif width==1:rows[i][5+value].add(acc)
   else:rows[i][value].add(endempty)
 result,det=determinize(rows,{acc},starts)
 return result,{'nfa':len(rows),'subset':det,'minimal':len(result[0])}

def accepts(dfa,x,n):
 rows,acc,q=dfa
 for i in range(n//2):
  q=rows[q][((x>>i)&1)+2*((x>>(n-1-i))&1)]
  if q<0:return False
 q=rows[q][5+((x>>(n//2))&1) if n%2 else 4]
 return q in acc


def encoded_dfa(dfa):
    rows, accepting, start = dfa
    return {"rows": rows, "accepting": sorted(accepting), "start": start}


def prefix_automata():
    """Build exact image languages after all four last-prefix operations."""
    current = ([(0, 0, 0, 0, 1, 1, 1), (-1,) * 7], {1}, 0)
    stages = []
    for operation, alpha in (("L", 1), ("F", 0), ("L", 1), ("P", 1)):
        current, counts = transform(current, operation, alpha)
        stages.append({"operation": operation, "alpha": alpha,
                       "counts": counts, "automaton": encoded_dfa(current)})
    return current, stages


def image_words(dfa, width):
    """Enumerate each accepted word of one width exactly once."""
    rows, accepting, start = dfa

    @lru_cache(None)
    def possible(state, pairs):
        if not pairs:
            return any(rows[state][letter] in accepting
                       for letter in ((5, 6) if width % 2 else (4,)))
        return any(target >= 0 and possible(target, pairs - 1) for target in rows[state][:4])

    def visit(state, depth, value):
        if depth == width // 2:
            for letter in ((5, 6) if width % 2 else (4,)):
                if rows[state][letter] in accepting:
                    yield value + ((letter - 5) << depth if width % 2 else 0)
        else:
            for letter, target in enumerate(rows[state][:4]):
                if target >= 0 and possible(target, width // 2 - depth - 1):
                    yield from visit(target, depth + 1, value + ((letter & 1) << depth)
                                     + ((letter >> 1) << (width - 1 - depth)))
    yield from visit(start, 0, 0)


class OutputQuery(TemporalGraph):
    """Exact membership in W^gap(I), with every finite output digit fixed."""
    def __init__(self, gap):
        if type(gap) is not int or not 0 <= gap <= 4:
            raise ValueError("query gap must be zero through four")
        self.gap = gap
        self.ops = (("L", 1), ("F", 0), ("L", 1), ("P", 1)) + (("L", 0), ("P", 1)) * gap
        self.grows = tuple(op in ("F", "P") for op, _ in self.ops)
        self.edges = lru_cache(maxsize=8192)(self._edges)

    def initials(self):
        result = []
        for free in (0, 1):
            highs = [int(op == "L") for op, _ in self.ops]
            highs[1] = free
            memory = [highs[i] if op == "F" else int(op == "P") for i, (op, _) in enumerate(self.ops)]
            result.append((pack(a for _, a in self.ops), pack(highs), pack(memory)))
        return result

    def output_center(self, state, width, value):
        c, d, k = state
        for phase in range(len(self.ops)):
            total = value + reverse(value, width) + (c >> phase & 1)
            if total >> width != (d >> phase & 1):
                return None
            value = total % (1 << width)
            if self.grows[phase]:
                value += (k >> phase & 1) << width
                width += 1
        return value, width

    def certificate(self, value, width):
        source_width = width - 2 - self.gap
        assert source_width >= 0 and 0 <= value < 1 << width
        frontier = set(self.initials())
        levels, transitions = [sorted(frontier)], []
        paths = {s: [] for s in frontier}
        for depth in range(source_width // 2):
            wanted = (value >> depth & 1, value >> (width - 1 - depth) & 1)
            row, following = [], {}
            for state in sorted(frontier):
                for symbol in range(4):
                    pair = (symbol & 1, symbol >> 1)
                    for target, output in self.edges(state, pair):
                        if output == wanted:
                            row.append([state, symbol, target])
                            following.setdefault(target, paths[state] + [pair])
            transitions.append(row)
            paths = following
            frontier = set(following)
            assert len(frontier) <= CAP
            levels.append(sorted(frontier))
        depth = source_width // 2
        center_width = width - 2 * depth
        center_value = value >> depth & ((1 << center_width) - 1)
        centers, witnesses = [], []
        for state in sorted(frontier):
            for central in range(1 << (source_width % 2)):
                output = self.output_center(state, source_width % 2, central)
                centers.append([state, central, output])
                if output == (center_value, center_width):
                    initial = sum((a << i) + (z << (source_width - 1 - i))
                                  for i, (a, z) in enumerate(paths[state])) + (central << depth)
                    witnesses.append([initial, source_width])
        return {"gap": self.gap, "output": [value, width], "source_width": source_width,
                "levels": levels, "transitions": transitions, "centers": centers,
                "witnesses": sorted(set(map(tuple, witnesses))), "accepted": bool(witnesses), "complete": True}

    def contains(self, value, width):
        source_width = width - 2 - self.gap
        if source_width < 0:
            return False
        states = set(self.initials())
        for depth in range(source_width // 2):
            wanted = (value >> depth & 1, value >> (width - 1 - depth) & 1)
            states = {target for state in states for target, pair in self.edges(state) if pair == wanted}
            if not states:
                return False
        depth = source_width // 2
        remaining = width - 2 * depth
        target = value >> depth & ((1 << remaining) - 1), remaining
        return any(self.output_center(state, source_width % 2, central) == target
                   for state in states for central in range(1 << (source_width % 2)))


def waiting_trace(value, width):
    from .binary_variable_returns import actual_gap_pair
    from .binary_waiting_loops import normalize_middle
    path, seen = [], {}
    for step in range(257):
        normalized = normalize_middle(value, width)
        path.append({"step": step, "middle": [value, width], "normalized": normalized})
        if normalized[:2] in seen:
            return {"status": "proved_infinite_wait", "cycle_start": seen[normalized[:2]], "trace": path}
        seen[normalized[:2]] = step
        row = actual_gap_pair(value, width)
        if row["kind"] != "loop":
            return {"status": row["kind"], "trace": path}
        value, width = row["middle"], row["middle_width"]
    return {"status": "cap_incomplete", "trace": path}


def build_certificate():
    image, stages = prefix_automata()
    queries = [OutputQuery(0).certificate(5029793, 23), OutputQuery(0).certificate(5, 3)]
    trace = waiting_trace(5029793, 23)
    assert trace["status"] == "proved_infinite_wait" and trace["cycle_start"] == 5
    value, width = trace["trace"][4]["middle"]
    stripped = []
    for padding in range(3):
        stripped.append([value, width])
        for gap in range(4):
            query = OutputQuery(gap).certificate(value, width)
            assert not query["accepted"]
            queries.append(query)
        value = (value - (1 << (width - 1))) // 2
        width -= 2
    following, counts = transform(image, "L", 0)
    try:
        transform(following, "P", 1)
    except StateLimit as failure:
        incomplete = {"first_wait_L0": counts, "first_wait_P1": failure.data}
    else:
        raise AssertionError("The diagnostic cap unexpectedly stopped applying")
    return {"schema": "binary-output-language-v1", "alphabet": {"pairs": [0, 1, 2, 3],
            "empty_center": 4, "zero_center": 5, "one_center": 6},
            "stages": stages, "queries": queries, "counterexample_input": [2068541, 21],
            "counterexample_waiting_middle": [5029793, 23], "stripped_four_wait_outputs": stripped,
            "waiting_trace": trace, "subset_cap_diagnostic": incomplete,
            "four_phase_candidate_disproved": True, "all_gap_padding_disproved": False,
            "fixed_cycle_family_is_new_asserted": False}

