"""Reconstruct every open row and finite center without importing the producer."""
from functools import lru_cache
import gzip
import hashlib
import json
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]


class Checker:
    def __init__(self, gap):
        self.alpha = (1, 0, 1, 1) + (0, 1) * gap + (0, 1, 0, 0)
        self.growth = (0, 1, 0, 1) + (0, 1) * gap + (0, 1, 0, 1)
        self.high = (1, 0, 1, 0) + (1, 0) * gap + (1, 1, 0, 0)
        self.count = len(self.alpha)
        self.row = lru_cache(maxsize=8192)(self._row)

    @staticmethod
    def packed(digits):
        return sum(x * 2 ** i for i, x in enumerate(digits))

    def starts(self):
        result = []
        for first in (0, 1):
            for final in (0, 1):
                h = list(self.high)
                h[1], h[-1] = first, final
                inserted = [int(g and not bit) for g, bit in zip(self.growth, h)]
                inserted[1], inserted[-1] = first, final
                result.append((self.packed(self.alpha), self.packed(h), self.packed(inserted)))
        return result

    def _row(self, state, pair=None):
        c, d, k = state
        out = set()
        for low, high in ((pair,) if pair is not None else ((0, 0), (1, 0), (0, 1), (1, 1))):
            paths = [(low, high, 0, 0, 0)]
            for i in range(self.count):
                following = []
                for a, z, nc, nd, nk in paths:
                    raw = a + z
                    low_total = raw + ((c // 2 ** i) % 2)
                    for high_digit in (0, 1):
                        inward = 2 * ((d // 2 ** i) % 2) + high_digit - raw
                        if inward not in (0, 1):
                            continue
                        following.append((low_total % 2, (k // 2 ** i) % 2 if self.growth[i] else high_digit,
                            nc + (low_total // 2) * 2 ** i, nd + inward * 2 ** i,
                            nk + (high_digit * 2 ** i if self.growth[i] else 0)))
                paths = following
            out.update(((a, b, m), (lo, hi)) for lo, hi, a, b, m in paths)
        return tuple(sorted(out))

    def center(self, state, digits):
        c, d, k = state
        for i in range(self.count):
            carry = (c >> i) & 1
            output = []
            for a, b in zip(digits, reversed(digits)):
                total = a + b + carry
                output.append(total % 2)
                carry = total // 2
            if carry != ((d >> i) & 1):
                return False
            if self.growth[i]:
                output.append((k >> i) & 1)
            digits = output
        return True

    def rejects_center(self, state):
        return not any(self.center(state, digits) for digits in ([], [0], [1]))

    def dead(self, state):
        return not self.row(state) and self.rejects_center(state)

    def verify(self, data):
        assert data["complete"] and data["retained_state_cap"] == 100000 and data["row_cache_entries"] == 8192
        states = [tuple(s) for s in data["states"]]
        assert states == sorted(set(states)) and len(states) <= 100000
        assert all(len(s) == 3 and all(type(x) is int and 0 <= x < 1 << self.count for x in s) for s in states)
        index = {s: i for i, s in enumerate(states)}
        front = {(s, False) for s in self.starts()}
        counts = []
        for _ in range(3):
            front = {(t, bad or pair != (0, 0)) for s, bad in front for t, pair in self.row(s)}
            counts.append(len(front))
        roots = {s for s, bad in front if bad}
        assert data["first_three_counts"] == counts and data["bad_frontier"] == len(roots)
        assert data["root_indices"] == sorted(index[s] for s in roots if s in index)
        dead_checks = 0
        for s in roots - index.keys():
            assert self.dead(s)
            dead_checks += 1
        assert len(data["successors"]) == len(states)
        raw_count = 0
        digest = hashlib.sha256()
        for i, s in enumerate(states):
            assert self.rejects_center(s)
            targets = sorted({t for t, _ in self.row(s)})
            assert targets, "Dead states must not be retained"
            raw_count += len(targets)
            assert data["successors"][i] == [index[t] for t in targets if t in index]
            for t in targets:
                if t not in index:
                    assert self.dead(t), (data["gap"], t)
                    dead_checks += 1
            digest.update((json.dumps([s, targets], separators=(",", ":")) + "\n").encode())
        reachable = set(data["root_indices"])
        pending = list(reachable)
        while pending:
            for j in data["successors"][pending.pop()]:
                if j not in reachable:
                    reachable.add(j)
                    pending.append(j)
        assert len(reachable) == len(states)
        assert data["raw_successor_count"] == raw_count
        assert data["raw_rows_digest"] == digest.hexdigest()
        assert data["dead_leaf_checks_with_repetition"] == dead_checks
        assert data["accepted_center_tests"] == 0
        small = []
        for n in range(6):
            for x in range(1 << n):
                output = full_integer(x, n, data["gap"])
                if output is not None:
                    y, width = output
                    assert width >= 6 and format(y, f"0{width}b").startswith("000") and y % 8 == 0
                    small.append([n, x, y, width])
        assert small == data["small_input_completions"]
        return {"gap": data["gap"], "retained_states": len(states), "raw_edges": raw_count,
                "dead_leaf_checks_with_repetition": dead_checks, "all_width_padding_verified": True}


def full_integer(middle, width, gap):
    number = (95 << (width + 7)) + (middle << 7) + 32
    expected = [(29, 98, 0), (64, 95, 1), (61, 97, 0), (0, 95, 1)]
    expected += [(125, 96, 0), (0, 95, 1)] * gap
    expected += [(125, 96, 0), (0, 96, 1), (3, 96, 0), (6, 96, 1)]
    for low, high, growth in expected:
        number += int(bin(number)[2:][::-1], 2)
        width += growth
        if number.bit_length() != width + 14 or number % 128 != low or number >> (width + 7) != high:
            return None
    return (number >> 7) % (1 << width), width


def main():
    path = "results/binary_short_padding_certificate.json.gz"
    data = json.loads(gzip.decompress((ROOT / path).read_bytes()))
    assert data["schema"] == "binary-short-padding-v1"
    for name, expected in data["source_hashes"].items():
        assert hashlib.sha256((ROOT / name).read_bytes()).hexdigest() == expected, name
    assert data["all_width_padding_for_gaps"] == [0, 1, 2, 3] and not data["arbitrary_gap_padding_asserted"]
    assert [r["gap"] for r in data["gaps"]] == list(range(4))
    rows = []
    for row in data["gaps"]:
        result = Checker(row["gap"]).verify(row)
        rows.append(result)
        print(json.dumps(result), flush=True)
    controls = 0
    for gap in range(4):
        checker = Checker(gap)
        for n in range(7):
            for x in range(1 << n):
                states = set(checker.starts())
                for depth in range(n // 2):
                    pair = (x >> depth & 1, x >> (n - 1 - depth) & 1)
                    states = {t for s in states for t, _ in checker.row(s, pair)}
                digits = [x >> (n // 2) & 1] if n % 2 else []
                assert any(checker.center(s, digits) for s in states) == (full_integer(x, n, gap) is not None)
                controls += 1
    result = {"status": "short_wait_all_width_padding_independently_verified", "gaps": rows,
              "full_integer_controls": controls, "certificate": path,
              "certificate_sha256": hashlib.sha256((ROOT / path).read_bytes()).hexdigest(),
              "validator": "scripts/validate_binary_short_padding.py",
              "validator_sha256": hashlib.sha256(Path(__file__).read_bytes()).hexdigest()}
    (ROOT / "results/binary_short_padding_validation.json").write_text(json.dumps(result, indent=2) + "\n")


if __name__ == "__main__":
    main()
