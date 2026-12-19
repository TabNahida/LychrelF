"""Record fixed-head transport, its infinite family, and ternary Q bounds."""
import gzip
from hashlib import sha256
import json
from pathlib import Path
import sys
ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))
from lychrelf.auxiliary_head_embeddings import certificate
from scripts.validate_auxiliary_head_embeddings import BOUND_FILES, CHECKPOINT, CHECKPOINT_SHA
from scripts.validate_binary_guarded_returns import preserve


def main():
    assert sha256((ROOT/CHECKPOINT).read_bytes()).hexdigest() == CHECKPOINT_SHA
    assert preserve(json.loads((ROOT/CHECKPOINT).read_text())) == 1169
    data = certificate()
    data.update(checkpoint=CHECKPOINT, checkpoint_sha256=CHECKPOINT_SHA,
                preserved_non_overview_bindings=1169,
                source_hashes={name: sha256((ROOT/name).read_bytes()).hexdigest()
                               for name in sorted(BOUND_FILES)})
    path = ROOT/'results/auxiliary_head_embeddings_certificate.json.gz'
    path.write_bytes(gzip.compress((json.dumps(data, indent=2)+'\n').encode(), mtime=0))
    print(json.dumps({'certificate': str(path.relative_to(ROOT)),
                      'family_controls': len(data['family_cases']),
                      'head_bases': [row['base'] for row in data['stationary_head_census'] if row['head_found']],
                      'literal_controls': data['literal_controls']['literal_controls']}))


if __name__ == '__main__':
    main()
