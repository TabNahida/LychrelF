"""Enumerate bounded exact output images; no all-width closure is inferred."""
import hashlib
import json
from pathlib import Path
import sys

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))
from lychrelf.binary_output_language import OutputQuery, image_words, prefix_automata, waiting_trace
from lychrelf.binary_variable_returns import actual_gap_pair
from lychrelf.binary_waiting_loops import normalize_middle


def main():
    automaton, _ = prefix_automata()
    queries = [OutputQuery(gap) for gap in range(4)]
    rows = []
    for width in range(3, 27):
        words = 0
        distinct = set()
        counterexamples = []
        for value in image_words(automaton, width):
            words += 1
            middle, n = value, width
            for _ in range(4):
                result = actual_gap_pair(middle, n)
                if result['kind'] != 'loop':
                    break
                middle, n = result['middle'], result['middle_width']
            else:
                if (middle, n) in distinct:
                    continue
                distinct.add((middle, n))
                core, core_width, padding = normalize_middle(middle, n)
                if padding >= 3 or (core, core_width) in ((5, 3), (13, 4)):
                    continue
                stripped, stripped_width = middle, n
                for _ in range(padding + 1):
                    if any(query.contains(stripped, stripped_width) for query in queries):
                        break
                    stripped = (stripped - (1 << (stripped_width - 1))) // 2
                    stripped_width -= 2
                else:
                    counterexamples.append({'source': [value, width], 'after_four': [middle, n],
                                            'waiting_outcome': waiting_trace(value, width)})
        row = {'source_width': width, 'image_words': words,
               'distinct_four_wait_outputs': len(distinct), 'counterexamples': counterexamples}
        rows.append(row)
        print(json.dumps({'source_width': width, 'image_words': words,
                          'distinct_four_wait_outputs': len(distinct),
                          'counterexamples': len(counterexamples)}), flush=True)
    files = ('scripts/explore_binary_output_images.py', 'lychrelf/binary_output_language.py',
             'lychrelf/binary_variable_returns.py', 'lychrelf/binary_waiting_loops.py')
    report = {'schema': 'binary-output-image-probe-v1', 'maximum_source_image_width': 26,
              'maximum_original_input_width': 24, 'rows': rows,
              'all_width_closure_asserted': False,
              'source_hashes': {name: hashlib.sha256((ROOT / name).read_bytes()).hexdigest() for name in files}}
    (ROOT / 'results/binary_output_image_probe.json').write_text(json.dumps(report, indent=2) + '\n')


if __name__ == '__main__':
    main()
