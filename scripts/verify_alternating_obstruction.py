#!/usr/bin/env python3
"""Direct two-step column controls for the all-period alternating obstruction."""
from itertools import product
import json
from pathlib import Path

REPORT = Path(__file__).resolve().parents[1] / "results/one_run_alternating.json"


def groups(b, cut):
    """Enumerate input pair sums and all four exterior carries by literal addition."""
    C, H, D, Z = cut
    for q in range(2*b-1):
        for c in (0, 1):
            c1, x = divmod(q+c, b)
            if c1 != C:
                continue
            h, y = divmod(q+H, b)
            for r in (0, 1):
                d, X = divmod(x+y+r, b)
                if d != D:
                    continue
                for f in (0, 1):
                    if x+y-b*f == Z:
                        yield (q, x+y, X, c, h, r, f)


def control(a, e):
    b = 3*a+1
    u, v = (2*a, a) if e else (a, 2*a)
    def target(t):
        return (e, e, t, u-t)
    rows = [set(groups(b, target(t))) for t in range(2)]
    unchanged = rows[1-e]
    expected = {(2*u, 2*v, u+t-(1-e), e, e, t, 1-e) for t in range(2)}
    if unchanged != expected:
        raise ValueError("predecessor formula")
    count = 0
    for t in (0, 1):
        for prev, cur in product(rows[t], rows[e]):
            high = cur[0]-prev[2]
            if 0 <= high < b:
                count += 1
    if (count == 0) != (a >= 3):
        raise ValueError("changed group compatibility")
    return dict(base=b, ordinary_digit=u, stable=len(unchanged),
                changed=len(rows[e]), compatible_changed=count)


def checks():
    return [control(a, e) for a in (*range(2, 33), 50, 100, 1000) for e in (0, 1)]


if __name__ == "__main__":
    rows = checks()
    REPORT.write_text(json.dumps(rows, indent=2)+"\n")
    print(len(rows), "two-group controls")
