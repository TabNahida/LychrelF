"""Classify exact core returns by width while leaving the integer base free.

Each symbolic state has two rational affine digits and eight carry bits.
Its base domain is an interval intersected with one arithmetic progression.
This is a bounded-width, all-base analysis, not an all-width classification.
"""

import argparse
from dataclasses import dataclass
from itertools import product
import json
from math import gcd
from pathlib import Path

from probe_core_base_arithmetic import reverse_width


@dataclass(frozen=True)
class Affine:
    a: int
    c: int = 0
    denominator: int = 1

    def __post_init__(self):
        divisor = gcd(gcd(self.a, self.c), self.denominator)
        object.__setattr__(self, "a", self.a // divisor)
        object.__setattr__(self, "c", self.c // divisor)
        object.__setattr__(self, "denominator", self.denominator // divisor)

    def __add__(self, other):
        if isinstance(other, int):
            other = Affine(0, other)
        den = max(self.denominator, other.denominator)
        assert den % self.denominator == den % other.denominator == 0
        return Affine(self.a * (den // self.denominator) + other.a * (den // other.denominator),
                      self.c * (den // self.denominator) + other.c * (den // other.denominator), den)

    __radd__ = __add__

    def __mul__(self, scalar):
        return Affine(self.a * scalar, self.c * scalar, self.denominator)

    __rmul__ = __mul__

    def __neg__(self):
        return self * -1

    def __sub__(self, other):
        return self + (-other)

    def __truediv__(self, divisor):
        return Affine(self.a, self.c, self.denominator * divisor)

    def value(self, base):
        value, remainder = divmod(self.a * base + self.c, self.denominator)
        assert remainder == 0
        return value

    def record(self):
        return [self.a, self.c, self.denominator]


BASE = Affine(1)


@dataclass(frozen=True)
class Domain:
    residue: int = 2
    modulus: int = 4
    lower: int = 2
    upper: object = None

    def bounded(self, lower=None, upper=None):
        lo = max(self.lower, lower) if lower is not None else self.lower
        hi = self.upper
        if upper is not None:
            hi = min(hi, upper) if hi is not None else upper
        lo += (self.residue - lo) % self.modulus
        if hi is not None:
            hi -= (hi - self.residue) % self.modulus
            if lo > hi:
                return None
            if lo == hi:
                return Domain(0, 1, lo, hi)
        return Domain(self.residue, self.modulus, lo, hi)

    def nonnegative(self, expression):
        a, c = expression.a, expression.c
        if a == 0:
            return self if c >= 0 else None
        if a > 0:
            return self.bounded(lower=-(c // a))
        return self.bounded(upper=c // (-a))

    def digit(self, expression):
        dom = self.nonnegative(expression)
        return dom.nonnegative(BASE - 1 - expression) if dom else None

    def integral(self, expression):
        den = expression.denominator
        a = expression.a * self.modulus
        c = expression.a * self.residue + expression.c
        common = gcd(a, den)
        if c % common:
            return None
        period = den // common
        if period == 1:
            return self
        shift = ((-c // common) * pow(a // common, -1, period)) % period
        modulus = self.modulus * period
        residue = (self.residue + self.modulus * shift) % modulus
        return Domain(residue, modulus, self.lower, self.upper).bounded()

    def zero(self, expression):
        if expression.a == 0:
            return self if expression.c == 0 else None
        base, remainder = divmod(-expression.c, expression.a)
        if remainder:
            return None
        return self.bounded(lower=base, upper=base)

    def record(self):
        return {"residue": self.residue, "modulus": self.modulus,
                "minimum_base": self.lower, "maximum_base": self.upper}


BITS = tuple(product((0, 1), repeat=8))


def starts():
    return [
        (Affine(0), BASE - 1, 0, 1, 1, 0, 0, 1, 1, 0),
        (BASE / 2, BASE - 1, 1, 1, 1, 0, 0, 1, 1, 0),
        ((BASE + 2) / 4, (BASE - 2) / 2, 1, 0, 0, 0, 1, 1, 1, 0),
        ((BASE + 2) / 4, BASE / 2, 1, 0, 0, 1, 1, 1, 1, 0),
    ]


def transitions(state, domain):
    p, t, cl, cr, dl, dr, el, er, hl, hr = state
    for cnl, cnr, dnl, dnr, enl, enr, hnl, hnr in BITS:
        sy = p - hl + BASE * hnl
        high = sy + hnr - BASE * hr
        dom = domain.digit(high)
        if dom is None:
            continue
        low = (sy - 2 * (2 * high + cl + cnr - BASE * (cnl + cr)
                         + dl - BASE * dnl + t)
               - el - enr + BASE * (enl + er)) / 4
        dom = dom.integral(low)
        if dom is None:
            continue
        dom = dom.digit(low)
        if dom is None:
            continue
        zl = low + high + cl - BASE * cnl
        zr = low + high + cnr - BASE * cr
        fl = zl + zr + dl - BASE * dnl
        fr = zl + zr + dnr - BASE * dr
        yl = fl + t + el - BASE * enl
        yr = fl + t + enr - BASE * er
        for digit in (zl, zr, fl, fr, yl, yr):
            dom = dom.digit(digit)
            if dom is None:
                break
        if dom is None:
            continue
        assert yl + yr + hl - BASE * hnl == p
        assert yl + yr + hnr - BASE * hr == high
        target = (low, fr, cnl, cnr, dnl, dnr, enl, enr, hnl, hnr)
        even = None
        if ((cnl, cnr) == (cr, cl) and (dnl, dnr) == (dr, dl)
                and enl == enr and hnl == hnr):
            even = dom.zero(low - high)
        yield target, dom, low, high, even


def odd_domain(state, domain):
    p, t, cl, cr, dl, dr, el, er, hl, hr = state
    if cl != cr or dl != dr:
        return None
    middle = 2 * t + el - BASE * er
    dom = domain.digit(middle)
    return dom.zero(2 * middle + hl - BASE * hr - p) if dom else None


def check_word(base, word):
    width = len(word)
    value = 0
    for digit in word:
        assert 0 <= digit < base
        value = value * base + digit
    original = value
    stages = []
    for ell in (width, width + 1):
        z = value + base * reverse_width(value, base, ell) + base - 1 - base ** ell
        assert 0 <= z < base ** (ell + 1)
        value = z + 1 + reverse_width(z, base, ell + 1)
        assert 0 <= value < base ** (ell + 1)
        stages.append({"central_value": str(z), "image_value": str(value)})
    assert value == (base - 1) * base ** (width + 1) + base * original
    return {"base": base, "width": width, "digits_most_first": word,
            "value": str(original), "stages": stages}


def analyze(max_width):
    # A retained path is enough for existential base classification; this
    # does not count the entire core language or all carry derivations.
    frontier = {(state, Domain()): ([state[0]], [], [state]) for state in starts()}
    layers, accepted = [], []

    def save(domain, low, high, states, even):
        if domain is None:
            return
        word = high + list(reversed(low[:-1] if even else low))
        record = {"width": len(word), "base_domain": domain.record(),
                  "affine_digits_most_first": [d.record() for d in word],
                  "center_parity": "even" if even else "odd",
                  "symbolic_state_path": [
                      {"low_digit": state[0].record(), "high_image_digit": state[1].record(),
                       "carries": list(state[2:])} for state in states]}
        if domain.lower == domain.upper:
            record["integer_witness"] = check_word(domain.lower, [d.value(domain.lower) for d in word])
        else:
            bases = [domain.lower + i * domain.modulus for i in range(3)]
            bases = [b for b in bases if domain.upper is None or b <= domain.upper]
            record["finite_witness_audits"] = [check_word(b, [d.value(b) for d in word]) for b in bases]
        accepted.append(record)

    for depth in range((max_width + 1) // 2):
        width = 2 * depth + 1
        next_frontier = {}
        edges = 0
        for (state, dom), (low, high, states) in frontier.items():
            save(odd_domain(state, dom), low, high, states, False)
            if width + 1 > max_width:
                continue
            for target, target_domain, low_digit, high_digit, even in transitions(state, dom):
                edges += 1
                low_next, high_next = low + [low_digit], high + [high_digit]
                states_next = states + [target]
                save(even, low_next, high_next, states_next, True)
                next_frontier.setdefault((target, target_domain), (low_next, high_next, states_next))
        layers.append({"depth": depth, "odd_core_width": width,
                       "symbolic_states": len(frontier), "symbolic_edges": edges,
                       "next_symbolic_states": len(next_frontier)})
        print(json.dumps(layers[-1]), flush=True)
        frontier = next_frontier
    minimum_width = {}
    for record in accepted:
        dom = record["base_domain"]
        if dom["minimum_base"] == dom["maximum_base"]:
            base = dom["minimum_base"]
            minimum_width[base] = min(minimum_width.get(base, record["width"]), record["width"])
    return {"status": "exact_all_base_bounded_width_classification",
            "proof_document": "docs/parametric-core-base-classification.md",
            "maximum_core_width": max_width, "base_cutoff": None,
            "base_class": "b == 2 modulo 4; other bases excluded by the prior universal theorem",
            "layers": layers, "accepting_paths": accepted,
            "isolated_bases_and_minimum_widths": dict(sorted(minimum_width.items())),
            "non_singleton_accepting_domains": [r for r in accepted if r["base_domain"]["minimum_base"] != r["base_domain"]["maximum_base"]],
            "novelty_claimed": False}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--max-width", type=int, default=9)
    parser.add_argument("--output", type=Path)
    args = parser.parse_args()
    if args.max_width < 1:
        parser.error("maximum width must be positive")
    result = analyze(args.max_width)
    output = args.output or Path(f"results/parametric_core_bases_width{args.max_width}.json")
    output.parent.mkdir(parents=True, exist_ok=True)
    output.write_text(json.dumps(result, indent=2) + "\n", encoding="utf-8")
    print(json.dumps({k: v for k, v in result.items() if k not in ("layers", "accepting_paths", "non_singleton_accepting_domains")}))


if __name__ == "__main__":
    main()
