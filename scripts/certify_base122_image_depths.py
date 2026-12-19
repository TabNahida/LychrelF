"""Produce exact image-depth controls and bind the all-depth proof premises."""
import gzip
import json
from pathlib import Path
import sys

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))
from lychrelf.base122_image_depths import build_certificate
from scripts.validate_base122_image_depths import (
    BOUND_FILES, CERTIFICATE, CHECKPOINT, CHECKPOINT_SHA, digest, preserve, read, verify_prerequisites,
)


def main():
    assert digest(CHECKPOINT) == CHECKPOINT_SHA
    count = preserve(read(CHECKPOINT))
    assert count == 3214
    data = build_certificate()
    data.update(checkpoint=CHECKPOINT, checkpoint_sha256=CHECKPOINT_SHA,
                preserved_non_overview_bindings=count,
                source_hashes={name: digest(name) for name in sorted(BOUND_FILES)},
                period_four_tail_check=verify_prerequisites())
    (ROOT/CERTIFICATE).write_bytes(gzip.compress(json.dumps(data, sort_keys=True).encode(), mtime=0))
    print(json.dumps({'certificate': CERTIFICATE, 'certificate_sha256': digest(CERTIFICATE),
                      'control_rows': len(data['controls'])}))


if __name__ == '__main__':
    main()
