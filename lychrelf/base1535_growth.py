"""Exact base-1535 stationary-growth obstruction and sharp delay at every width."""
from itertools import product
import sys
from .auxiliary_stationary_rays import q_step, root_cycle, radial_prefix
from .critical_odd_growth import LanguageDAG, analyze
from .stationary_plateau_buffers import transitions

BASE = 1535
ROOTS = ((0,0,1,0,0), (0,0,1,1,1))
PAIRS = (
    765,1539,757,1554,727,1614,607,1854,128,509,2050,2037,
    2062,2012,2112,1913,9,747,1575,685,1698,439,2189,1760,
    315,136,494,2080,1977,2182,1773,289,188,390,2288,1562,
    710,1648,539,1989,2159,1819,197,372,23,720,1629,577,
    1914,8,749,1571,693,1682,471,2125,1888,59,647,1775,
    286,194,379,9,748,1573,689,1690,455,2157,1824,187,
    391,2286,1566,702,1664,507,2053,2031,2074,1988,2160,1817,
    201,364,39,688,1693,449,2169,1800,235,296,175,416,
    2236,1666,502,2063,2011,2114,1909,17,731,1607,621,1826,
    184,397,2274,1590,654,1760,316,134,498,2072,1993,2150,
    1837,161,443,2182,1774,287,192,383,1,764,1541,753,
    1562,711,1646,543,1981,2175,1787,261,244,279,209,349,
    69,628,1813,210,346,75,616,1837,162,441,2186,1766,
    303,160,446,2176,1786,263,240,287,193,381,5,756,
    1557,721,1626,583,1902,32,701,1667,501,2065,2007,2122,
    1893,49,667,1735,366,34,698,1673,489,2089,1959,2218,
    1701,432,2203,1732,371,24,718,1633,569,1929,2279,1579,
    676,1716,403,2261,1616,602,1864,108,549,1970,2197,1743,
    349,68,630,1809,218,330,107,552,1964,2209,1719,396,
    2275,1588,658,1752,332,102,562,1944,2249,1639,556,1955,
    2227,1683,468,2131,1876,83,599,1871,94,577,1915,6,
    753,1563,709,1650,535,1997,2143,1851,133,499,2070,1997,
    2142,1853,129,507,2054,2029,2078,1980,2176,1785,265,236,
    295,177,412,2244,1650,534,1999,2139,1859,117,531,2006,
    2125,1887,61,643,1783,270,226,315,137,492,2084,1969,
    2198,1741,353,60,646,1777,282,202,363,41,684,1701,
    433,2201,1736,363,40,686,1697,441,2185,1768,299,168,
    430,2208,1722,390,2287,1564,706,1656,523,2021,2095,1946,
    2244,1649,536,1995,2147,1843,149,467,2134,1870,95,192,
    575,192,575,2109,578,2101,595,2066,666,1923,570,197,
)


def advance(stack, symbol):
    paths = [((), ())]
    for q in stack:
        paths = [(states+(target,), outputs+(out,))
                 for states, outputs in paths
                 for out, target in transitions(BASE, q, outputs[-1] if outputs else symbol)]
    return paths


def close(q, center):
    c,d,e,f,p = q
    if center is None:
        return [((), p)] if c == d and e == f else []
    first = 2*center+c-BASE*d
    low = 2*first+e-BASE*f
    return [((low+p,), None)] if 0 <= first < BASE and 0 <= low < BASE else []


def accepts(stack, center):
    words = {((), center)}
    for q in stack:
        following = set()
        for pairs, middle in words:
            paths = {(q, ())}
            for symbol in pairs:
                paths = {(target, output+(out,)) for carry, output in paths
                         for out, target in transitions(BASE, carry, symbol)}
            for carry, output in paths:
                for ending, new_middle in close(carry, middle):
                    following.add((output+ending, new_middle))
        words = following
    return bool(words)


def family_certificate():
    pattern = tuple(row['input_symbol'] for row in root_cycle(BASE))
    assert len(PAIRS) == len(pattern) == 360 and PAIRS != pattern
    states = {(stack, 0) for stack in product(ROOTS, repeat=3)}
    layers = [sorted(states)]
    for symbol, wanted in zip(PAIRS, pattern):
        states = {(following, mask | int(outputs[0] != wanted) | 2*int(outputs[1] != wanted))
                  for stack, mask in states for following, outputs in advance(stack, symbol)
                  if outputs[2] == wanted}
        layers.append(sorted(states))
    assert len(states) == 8 and {mask for _, mask in states} == {3}
    current = {stack for stack, mask in states}
    seen, unary = {}, []
    while True:
        key = tuple(sorted(current))
        unary.append({'states': key, 'even_acceptance': any(accepts(q, None) for q in current),
                      'odd_zero_acceptance': any(accepts(q, 0) for q in current)})
        if key in seen:
            repeat = seen[key]
            break
        seen[key] = len(unary)-1
        current = {following for stack in current for following, _ in advance(stack, 0)}
    assert repeat == 3 and len(unary) == 5
    assert all(row['even_acceptance'] and row['odd_zero_acceptance'] for row in unary)
    return {'stationary_pattern': pattern, 'source_outer_pairs': PAIRS,
            'repeated_center_digit': 0, 'minimum_center_length': 0,
            'prefix_layers': layers, 'unary_layers': unary,
            'repeat_from': repeat, 'repeat_at': len(unary)-1,
            'all_nonnegative_center_lengths_first_enter_S_at_time_three': True}


def entry_exclusion(pattern, maps):
    dag, width, node = LanguageDAG(BASE), 719+maps, 1
    if width % 2:
        node = dag.node((x, node) for x in range(BASE))
    for _ in range(width//2-len(pattern)):
        node = dag.node((x, node) for x in range(2*BASE-1))
    for x in reversed(pattern):
        node = dag.node(((x, node),))
    roots = [node]
    for source_width in range(width-1, 718, -1):
        node = dag.finite_preimage(node, source_width)
        roots.append(node)
    assert node == 0
    nodes, ids = dag.export(roots)
    return {'maps': maps, 'source_width': 719, 'nodes': nodes,
            'roots': [ids[root] for root in roots],
            'word_counts': [dag.count(root) for root in roots]}


def literal_controls():
    low = [min(x, BASE-1) for x in PAIRS]
    high = [x-y for x,y in zip(PAIRS, low)]
    pattern = [row['input_symbol'] for row in root_cycle(BASE)]
    rows = []
    for m in (0,1,2,3,4,5,6,7,8,16,31):
        digits = low+[0]*m+high[::-1]
        state = (sum(x*BASE**i for i,x in enumerate(digits)), len(digits))
        trace = [state]
        for _ in range(3):
            state = q_step(*state, BASE)
            assert state is not None
            trace.append(state)
        flags = [radial_prefix(*state, BASE, 360) == pattern for state in trace]
        assert flags == [False,False,False,True]
        rows.append({'center_length': m, 'states': trace, 'S_prefix_flags': flags})
    return rows


def build_certificate():
    sys.setrecursionlimit(max(sys.getrecursionlimit(), 10000))
    row = analyze(BASE)
    return {'schema': 'base1535-growth-v1', 'base_result': row,
        'entry_exclusions': [entry_exclusion(row['stationary_pattern'], t) for t in range(1,5)],
        'family': family_certificate(), 'literal_controls': literal_controls(),
        'proved_minimum_initial_width': 720,
        'depth_theorem': 'S-depth k>=1 implies n>=720+717*(k-1)',
        'mixed_block_count_growth_cycles_excluded': True,
        'width719_necessary_basin_boundary_is_not_realized_by_S_entry': True,
        'sharp_entry_delay': 3,
        'minimum_width_realizing_first_S_entry_at_time_three': 720,
        'sharp_at_every_width_at_least_720': True,
        'arbitrary_Q_orbit_termination_asserted': False,
        'ordinary_lychrel_existence_asserted': False,
        'all_critical_odd_bases_without_base_bound_asserted': False}
