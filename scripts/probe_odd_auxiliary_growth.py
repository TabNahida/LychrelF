"""Generate the bounded base census of exact all-width obstruction premises."""
import gzip
from hashlib import sha256
import json
from pathlib import Path
import sys
import subprocess
import tempfile

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))
from lychrelf.odd_auxiliary_growth import build_evidence
from scripts.validate_binary_guarded_returns import preserve

CHECKPOINT = 'results/auxiliary_checkpoint_verification.json'
CHECKPOINT_SHA = '659f70e8a32e23fd2cd4cdf484853e726942db2f8413aa9f71354f9c306be8c1'
SOURCES = ('docs/odd-auxiliary-growth.md', 'lychrelf/odd_auxiliary_growth.py',
           'scripts/probe_odd_auxiliary_growth.py', 'scripts/validate_odd_auxiliary_growth.py',
           'tests/test_odd_auxiliary_growth.py', 'scripts/odd_auxiliary_growth_search.cpp',
           'lychrelf/auxiliary_stationary_rays.py',
           'docs/auxiliary-stationary-rays.md', 'docs/auxiliary-growth-returns.md')


def main():
    assert sha256((ROOT/CHECKPOINT).read_bytes()).hexdigest() == CHECKPOINT_SHA
    assert preserve(json.loads((ROOT/CHECKPOINT).read_text())) == 1169
    data = build_evidence()
    with tempfile.TemporaryDirectory(prefix='odd-growth-') as directory:
        binary = str(Path(directory)/'search')
        subprocess.run(['g++', '-O3', '-std=c++17',
                        str(ROOT/'scripts/odd_auxiliary_growth_search.cpp'), '-o', binary], check=True)
        output = subprocess.run([binary], check=True, capture_output=True, text=True).stdout
    rows = [json.loads(line) for line in output.splitlines()]
    data['base_five_search'] = {'source_width_range': [0, 12], 'map_limit': 32,
        'rows': rows, 'total_radial_sources': sum(row['radial_sources'] for row in rows),
        'independent_second_census_through_width': 6,
        'independent_second_full_census_asserted': False,
        'finite_census_used_as_unbounded_proof': False}
    data.update(checkpoint=CHECKPOINT, checkpoint_sha256=CHECKPOINT_SHA,
                preserved_non_overview_bindings=1169,
                source_hashes={name: sha256((ROOT/name).read_bytes()).hexdigest() for name in SOURCES})
    name = 'results/odd_auxiliary_growth.json.gz'
    (ROOT/name).write_bytes(gzip.compress((json.dumps(data, indent=2)+'\n').encode(), mtime=0))
    print(json.dumps({'artifact': name, 'bases': len(data['bases']),
                      'proved_obstruction_bases': data['proved_obstruction_bases'],
                      'unresolved_bases': data['unresolved_bases']}))


if __name__ == '__main__':
    main()
