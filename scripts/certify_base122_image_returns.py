"""Bind exact query scopes and independently replayed finite positive edges."""
from collections import Counter
import gzip
import json
from pathlib import Path
import sys
ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))
from scripts.validate_base122_image_returns import CHECKPOINT, CHECKPOINT_SHA, CERTIFICATE, FILES, digest, check_records, rank_dependency
from scripts.validate_binary_guarded_returns import preserve


def build():
    assert digest(ROOT/CHECKPOINT) == CHECKPOINT_SHA
    assert preserve(json.loads((ROOT/CHECKPOINT).read_text())) == 3214
    records = json.loads((ROOT/'results/base122_image_returns_solver_probe.json').read_text())['records']
    queries = json.loads(gzip.decompress((ROOT/'results/base122_image_returns_solver_queries.json.gz').read_bytes()))
    witnesses = check_records(records, queries)
    return {'schema': 'base122-image-return-certificate-v1',
            'checkpoint': CHECKPOINT, 'checkpoint_sha256': CHECKPOINT_SHA,
            'preserved_non_overview_bindings': 3214,
            'source_hashes': {name: digest(ROOT/name) for name in sorted(FILES)},
            'query_status_counts': dict(Counter(r['status'] for r in records)),
            'finite_witnesses': witnesses,
            'padding_rank_dependency': rank_dependency(),
            'positive_cycle_found': any(w['is_cycle'] for w in witnesses),
            'solver_unsat_used_as_proof': False, 'infinite_seed_found': False}


def main():
    data = build()
    (ROOT/CERTIFICATE).write_bytes(gzip.compress(json.dumps(data, separators=(',', ':')).encode(), mtime=0))
    print(json.dumps({'certificate': CERTIFICATE, 'certificate_sha256': digest(ROOT/CERTIFICATE),
                      'query_status_counts': data['query_status_counts']}))


if __name__ == '__main__': main()
