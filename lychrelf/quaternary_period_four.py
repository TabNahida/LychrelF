"""Exact finite carry proof that quaternary Q growth language L_4 equals L_1."""
import json
from pathlib import Path
import subprocess
import tempfile

from .quaternary_auxiliary_defects import growth_dfa

ROOT = Path(__file__).resolve().parents[1]


def period_four_graph():
    """Exhaust the eight-layer carry graph using compact exact C++ arithmetic.

    The executable has no search cap. Its output records every reachable
    product state, edge, and exact center closure for independent verification.
    """
    _, transitions, even, odd = growth_dfa()
    with tempfile.TemporaryDirectory(prefix='quaternary-period-four-') as directory:
        directory = Path(directory)
        binary, table, output = (directory/name for name in ('producer', 'dfa.txt', 'graph.json'))
        table.write_text(str(len(transitions))+'\n'+''.join(
            ' '.join(map(str, row))+' '+str(int(even[i])+sum(1 << (x+1) for x in odd[i]))+'\n'
            for i, row in enumerate(transitions)))
        subprocess.run(['g++', '-O3', '-std=c++17', str(ROOT/'scripts/quaternary_period_four.cpp'),
                        '-o', str(binary)], check=True)
        with output.open('w') as stream:
            subprocess.run([str(binary), str(table)], stdout=stream, check=True)
        return json.loads(output.read_text())


def build_certificate():
    graph = period_four_graph()
    assert graph['complement_accepting_center_labels'] == 0
    return {
        'schema': 'quaternary-period-four-v1', 'base': 4, 'map': 'Q',
        'retained_leading_zeros': True, 'empty_source_included': True,
        'stationary_pair': 2, 'growth_language_equality': 'L_4 = L_1 at every finite retained width',
        'all_width_period_four_exclusion_proved': True,
        'excluded_least_normalized_periods_with_predecessor': [2, 3, 4],
        'all_temporal_periods_excluded': False,
        'every_infinite_orbit_enters_two_map_growth_language_asserted': False,
        'ordinary_lychrel_existence_asserted': False,
        'state_or_width_cap_used': False,
        'graph': graph,
    }
