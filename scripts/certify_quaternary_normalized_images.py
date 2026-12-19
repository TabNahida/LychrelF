#!/usr/bin/env python3
"""Write the exact normalized-Q-image language certificate."""
import gzip
from hashlib import sha256
import json
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from lychrelf.quaternary_normalized_images import build_certificate
from scripts.validate_quaternary_normalized_images import BOUND_FILES, CHECKPOINT, CHECKPOINT_SHA, CERTIFICATE
from scripts.validate_binary_guarded_returns import preserve

if __name__ == '__main__':
    root = Path(__file__).resolve().parents[1]
    assert sha256((root/CHECKPOINT).read_bytes()).hexdigest() == CHECKPOINT_SHA
    assert preserve(json.loads((root/CHECKPOINT).read_text())) == 1315
    destination = root/CERTIFICATE
    certificate = build_certificate()
    certificate.update(checkpoint=CHECKPOINT, checkpoint_sha256=CHECKPOINT_SHA,
                       preserved_non_overview_bindings=1315,
                       source_hashes={name: sha256((root/name).read_bytes()).hexdigest()
                                      for name in sorted(BOUND_FILES)})
    with destination.open('wb') as raw:
        with gzip.GzipFile(filename='', mode='wb', fileobj=raw, mtime=0) as stream:
            stream.write((json.dumps(certificate, sort_keys=True, separators=(',', ':'))+'\n').encode())
    print(json.dumps({'certificate': str(destination), 'states': certificate['dfa']['state_count'],
                      'accepted_controls': sum(r['accepted'] for r in certificate['controls'])}))
