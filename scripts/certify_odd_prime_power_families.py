"""Write reproducible arithmetic controls without expanding stationary words."""
from pathlib import Path
import json
import sys

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))
from lychrelf.odd_prime_power_families import build
from scripts.validate_odd_prime_power_families import (
    BOUND_FILES, CERTIFICATE, CHECKPOINT, CHECKPOINT_SHA, digest, preserve,
)


def main():
    assert digest(CHECKPOINT) == CHECKPOINT_SHA
    assert preserve(json.loads((ROOT/CHECKPOINT).read_text())) == 3650
    data = build()
    data.update(checkpoint=CHECKPOINT, checkpoint_sha256=CHECKPOINT_SHA,
                preserved_non_overview_bindings=3650,
                source_hashes={name: digest(name) for name in sorted(BOUND_FILES)})
    (ROOT/CERTIFICATE).write_text(json.dumps(data, indent=2)+'\n')
    print(json.dumps({'certificate': CERTIFICATE, 'members': len(data['members']),
                      'valuation_classes': len(data['valuation_classes'])}))


if __name__ == '__main__':
    main()
