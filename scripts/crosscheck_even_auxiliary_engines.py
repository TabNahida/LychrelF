#!/usr/bin/env python3
"""Independent literal-integer cross-check of three finite C++ censuses."""
import hashlib
import json
from pathlib import Path
import subprocess
import time
import tempfile

ROOT = Path(__file__).resolve().parents[1]
REPORT = ROOT / 'results/even_auxiliary_engine_crosscheck.json'
SOURCES = {
    'Q': ROOT / 'scripts/even_auxiliary_growth.cpp',
    'F': ROOT / 'scripts/even_auxiliary_critical_growth.cpp',
    'lifetime': ROOT / 'scripts/even_auxiliary_lifetime.cpp',
}

PADDING = {
    4: [2],
    12: [9, 15, 15, 14, 16, 13, 7, 7, 8, 6],
    14: [11, 17, 19, 15, 9, 7],
    24: [21, 28, 14, 17, 12],
    34: [31, 38, 24, 17],
}

def digest(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()

def reverse_fixed(value, width, base):
    result = 0
    for _ in range(width):
        value, digit = divmod(value, base)
        result = result * base + digit
    assert value == 0
    return result

def q_map(value, width, base):
    first = value + reverse_fixed(value, width, base)
    if first >= base ** width:
        return None
    return first + reverse_fixed(first, width, base) + 1

def f_map(value, width, base):
    power = base ** width
    first = value + reverse_fixed(value, width, base) - power
    if first < 0:
        return None
    second = first + reverse_fixed(first, width, base) + 1
    if second >= power:
        return None
    return (base - 1) * power + second

def center_count(width, base):
    return (2 * base - 1) ** (width // 2) * (base if width % 2 else 1)

def decode(code, width, base):
    value = 0
    for index in range(width // 2):
        code, total = divmod(code, 2 * base - 1)
        value += min(total, base - 1) * base ** index
        value += max(total - (base - 1), 0) * base ** (width - 1 - index)
    if width % 2:
        value += code * base ** (width // 2)
        assert code < base
    else:
        assert code == 0
    assert 0 <= value < base ** width
    return value

def radial_pairs(value, width, base):
    return [
        (value // base ** index) % base
        + (value // base ** (width - 1 - index)) % base
        for index in range(width // 2)
    ]

def encode(value, width, base):
    pairs = radial_pairs(value, width, base)
    result = sum(total * (2 * base - 1) ** index
                 for index, total in enumerate(pairs))
    if width % 2:
        result += ((value // base ** (width // 2)) % base) * (2 * base - 1) ** (width // 2)
    return result

def growth_row(kind, base, original_width, padding, maximum_blocks=3):
    duration = 2 * len(padding)
    failures = [0] * (duration * maximum_blocks)
    returns = [{'blocks': q, 'survivors': 0, 'edges': []}
               for q in range(1, maximum_blocks + 1)]
    step = q_map if kind == 'Q' else f_map
    count = center_count(original_width, base)
    for source in range(count):
        value = decode(source, original_width, base)
        assert encode(value, original_width, base) == source
        width = original_width
        for elapsed in range(1, duration * maximum_blocks + 1):
            output = step(value, width, base)
            if output is None:
                failures[elapsed - 1] += 1
                break
            value, width = output, width + 1
            assert 0 <= value < base ** width
            if elapsed % duration:
                continue
            blocks = elapsed // duration
            entry = returns[blocks - 1]
            entry['survivors'] += 1
            cut = blocks * len(padding)
            if radial_pairs(value, width, base)[:cut] != padding * blocks:
                continue
            center = (value // base ** cut) % base ** original_width
            entry['edges'].append([source, encode(center, original_width, base)])
    return {
        'base': base, 'width': original_width, 'centers': count,
        'period_pairs': len(padding), 'maximum_blocks': maximum_blocks,
        'failures': failures, 'returns': returns,
    }

def lifetime_row(base, width, cap):
    count = center_count(width, base)
    lengths = []
    for source in range(count):
        value, retained_width = decode(source, width, base), width
        lifetime = 0
        while lifetime < cap:
            output = q_map(value, retained_width, base)
            if output is None:
                break
            value, retained_width = output, retained_width + 1
            lifetime += 1
        lengths.append(lifetime)
    longest = max(lengths)
    return {
        'base': base, 'width': width, 'count': count, 'cap': cap,
        'capped': lengths.count(cap), 'longest': longest,
        'examples': [code for code, length in enumerate(lengths) if length == longest][:20],
    }

def compare(actual, expected, context):
    if actual != expected:
        differing = [key for key in actual.keys() | expected.keys() if actual.get(key) != expected.get(key)]
        raise AssertionError(f'{context}: differences in {differing}\nActual: {actual}\nExpected: {expected}')

def main():
    with tempfile.TemporaryDirectory(prefix="even-engine-check-") as directory:
        BINARIES = {kind: str(Path(directory)/kind) for kind in SOURCES}
        start = time.monotonic()
        before = {name: digest(path) for name, path in SOURCES.items()}
        script_hash = digest(Path(__file__))
        lines = [
            'Independent C++ census cross-check',
            '',
            'Method: standalone Python integer arithmetic; fixed-width reversal via repeated divmod.',
            'No producer arithmetic, parser, or cached census results were imported.',
            'Q(c,m) = s + R_m(s) + 1, s = c + R_m(c), defined iff s < b^m.',
            'F(c,m) = (b-1)b^m + z, h = c + R_m(c) - b^m, z = h + R_m(h) + 1,',
            'defined iff h >= 0 and z < b^m.',
            'Radial centers were independently decoded and encoded with radix 2b-1 and optional central radix b.',
            'All output fields were compared for exact equality, including ordered edge lists and examples.',
            'No discrepancies found if all checks below say PASS.',
            '',
            'Reproduction: python3 scripts/crosscheck_even_auxiliary_engines.py',
            'Build commands:',
        ]
        for name, source in SOURCES.items():
            command = ['g++', '-O2', '-std=c++17', str(source.relative_to(ROOT)), '-o', BINARIES[name]]
            subprocess.run(command, cwd=ROOT, check=True)
            lines.append('  ' + ' '.join(command))
        lines.extend(['', 'Growth scopes: maximum_blocks=3; one row for every width, including width zero.'])
        row_count = total_inputs = total_edges = 0
        for kind, bases, maximum_width in [('Q', list(PADDING), 4), ('F', [6, 122], 3)]:
            for base in bases:
                padding = PADDING[base] if kind == 'Q' else [base - 1]
                command = [BINARIES[kind], str(base), str(maximum_width), '3', '0', ','.join(map(str, padding))]
                actual_rows = [json.loads(line) for line in subprocess.check_output(command, text=True).splitlines()]
                assert len(actual_rows) == maximum_width + 1
                lines.append('Command: ' + ' '.join(command))
                for width, actual in enumerate(actual_rows):
                    expected = growth_row(kind, base, width, padding)
                    compare(actual, expected, f'{kind} base={base} width={width}')
                    edge_counts = [len(entry['edges']) for entry in expected['returns']]
                    survivors = [entry['survivors'] for entry in expected['returns']]
                    lines.append(f'  PASS {kind} b={base} width={width} inputs={expected["centers"]} survivors={survivors} edges={edge_counts}')
                    row_count += 1
                    total_inputs += expected['centers']
                    total_edges += sum(edge_counts)
        lines.extend(['', 'Lifetime scopes: cap=32; exact count, capped, longest, and first 20 ordered examples.'])
        for base in [122, 140]:
            command = [BINARIES['lifetime'], str(base), '2', '32']
            actual_rows = [json.loads(line) for line in subprocess.check_output(command, text=True).splitlines()]
            assert len(actual_rows) == 3
            lines.append('Command: ' + ' '.join(command))
            for width, actual in enumerate(actual_rows):
                expected = lifetime_row(base, width, 32)
                compare(actual, expected, f'lifetime base={base} width={width}')
                lines.append(f'  PASS lifetime b={base} width={width} inputs={expected["count"]} capped={expected["capped"]} longest={expected["longest"]} examples={expected["examples"]}')
                row_count += 1
                total_inputs += expected['count']
        after = {name: digest(path) for name, path in SOURCES.items()}
        assert before == after, 'Source changed during cross-check; recompile and rerun.'
        lines.extend(['', 'Source SHA256 (identical before compilation and after all comparisons):'])
        for name, path in SOURCES.items():
            lines.append(f'  {before[name]}  {path.relative_to(ROOT)}')
        lines.extend([
            '',
            f'PASS: {row_count} complete output rows; {total_inputs} total enumerated inputs across scopes; {total_edges} growth edges compared.',
            f'Elapsed seconds: {time.monotonic() - start:.3f}',
            'Scope limitation: small complete scopes; this is not a second large census.',
            'Finite capped survivors do not constitute infinite-orbit proofs.',
            'This cross-check establishes consistency with the stated finite maps, not novelty or a simpler independent persistence route for F.',
        ])
        assert digest(Path(__file__)) == script_hash
        report = {
            'status': 'even_auxiliary_engines_small_census_verified',
            'source_hashes': {str(path.relative_to(ROOT)): before[name] for name, path in SOURCES.items()},
            'source_files_unchanged_during_check': True,
            'complete_rows': row_count, 'enumerated_inputs': total_inputs, 'growth_edges': total_edges,
            'growth_maximum_blocks': 3,
            'Q_scopes': {str(b): [0, 4] for b in PADDING},
            'F_scopes': {'6': [0, 3], '122': [0, 3]},
            'lifetime_scopes': {'122': [0, 2], '140': [0, 2]}, 'lifetime_cap': 32,
            'second_complete_large_census': False,
            'ordinary_lychrel_existence_asserted': False,
            'comparison_log': lines,
        }
        report['source_hashes']['scripts/crosscheck_even_auxiliary_engines.py'] = script_hash
        REPORT.write_text(json.dumps(report, indent=2)+'\n')
        print(json.dumps({key: value for key, value in report.items() if key not in ('source_hashes', 'comparison_log')}))


if __name__ == "__main__":
    main()
