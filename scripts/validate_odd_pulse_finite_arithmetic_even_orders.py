#!/usr/bin/env python3
"""Classify every even-root order up to 8004 and certify the finite-cover exclusions."""

from hashlib import sha256
import json
from math import gcd, isqrt
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
BASELINE = "results/residual_pulse_checkpoint_verification.json"
BASELINE_HASH = "b035d91c37a3b8cd2e457e98cc16d70472c735df47beb8e5c591257bc2c0df84"
EXPECTED = [
 (1781,204,13),(2917,972,311),(3973,476,81),(4597,1532,787),
 (4901,1092,193),(5413,1804,1249),(5653,1884,651),(6997,2332,2159),
 (8501,1700,497),(9461,1892,679),(10933,2436,1453),(11861,1428,53),
 (12037,708,415),(15493,5164,4135),(22453,7484,3067),
 (34229,3948,3157),(35381,7076,155),(36389,3308,2531),
 (50261,7180,4005),(52949,6108,2701),(63157,7820,4433),
 (65557,7284,4771),(117637,4524,1417),(139477,5364,1573),
 (167557,6444,3313),(819397,7820,1237),(887653,6828,1465)]
TIMES = [90,16,16,10,10,10,10,10,12,12,14,16,18,16,12,14,14,14,20,20,18,38,18,16,18,22,20]
FAILURES = [28197,41605,125829,153957,163845,267813,449829,617093,652805,
            791845,2621445,3406053,10496005,41893605,41943045,115050789,167731205]


def factor(value):
    """Return a complete factorization by deterministic trial division."""
    assert value >= 1
    answer = {}
    divisor = 2
    while divisor * divisor <= value:
        while value % divisor == 0:
            answer[divisor] = answer.get(divisor, 0) + 1
            value //= divisor
        divisor = 3 if divisor == 2 else divisor + 2
    if value > 1:
        answer[value] = answer.get(value, 0) + 1
    return answer


def verify_factorization(value, factors):
    product = 1
    for prime, exponent in factors.items():
        assert prime >= 2 and exponent > 0
        assert all(prime % divisor for divisor in range(2, isqrt(prime) + 1))
        product *= prime ** exponent
    assert product == value


def divisors(factors):
    answer = [1]
    for prime, exponent in factors.items():
        answer = [old * prime ** power for old in answer
                  for power in range(exponent + 1)]
    return sorted(answer)


def cyclic_group(modulus, order):
    """Build the whole group, asserting the claimed exact order."""
    answer = {}
    value = 1
    for exponent in range(order):
        assert value not in answer
        answer[value] = exponent
        value = -2 * value % modulus
    assert value == 1 and len(answer) == order
    return answer


def classify_even_orders():
    counts = dict(gcds=0, nontrivial=0, divisors=0, congruence=0,
                  exact_order=0, even_root=0, positive=0)
    gcd_rows, dispositions, accepted = [], [], []
    prime_support = set()
    for h in range(1, 2002, 2):
        G = gcd(4 ** h + 1, 3 ** (2*h) + 5 ** (2*h))
        counts["gcds"] += 1
        assert gcd(G, 30) == 1
        assert gcd(G, gcd(4**h+1, 3**h-5**h)) == 1
        assert gcd(G, gcd(4**h+1, 3**h+5**h)) == 1
        if G == 1:
            continue
        counts["nontrivial"] += 1
        factors = factor(G)
        verify_factorization(G, factors)
        prime_support.update(factors)
        gcd_rows.append(dict(h=h, gcd=G, factors=factors))
        for N in divisors(factors):
            counts["divisors"] += 1
            if N <= 9 or N % 16 != 5:
                continue
            counts["congruence"] += 1
            L = 4*h
            assert pow(-2, L, N) == 1 and pow(-2, L//2, N) == N-1
            row = dict(N=N, h=h)
            bad = [p for p in factor(L) if pow(-2, L//p, N) == 1]
            if bad:
                row.update(status="proper_divisor_order", obstructing_prime_divisors=bad)
                dispositions.append(row)
                continue
            counts["exact_order"] += 1
            H = cyclic_group(N, L)
            e = H.get(3*pow(5, -1, N) % N)
            if e is None or e % 2 != 1:
                row.update(status="ratio_logarithm_not_odd", exponent=e)
                dispositions.append(row)
                continue
            counts["even_root"] += 1
            if 5 in H:
                row.update(status="stationary_positivity_fails", exponent=e, five_exponent=H[5])
                dispositions.append(row)
                continue
            counts["positive"] += 1
            row.update(status="accepted", exponent=e)
            dispositions.append(row)
            accepted.append(dict(N=N, L=L, exponent=e, factors=factor(N)))
    accepted.sort(key=lambda row: row["N"])
    assert [(r["N"],r["L"],r["exponent"]) for r in accepted] == EXPECTED
    assert counts == dict(gcds=1001, nontrivial=626, divisors=5037, congruence=1052,
                          exact_order=431, even_root=83, positive=27)
    assert len(prime_support) == 202 and max(prime_support) == 205081
    return dict(order_bound=8004, h_bound=2001, counts=counts, accepted=accepted,
                gcd_rows=gcd_rows, candidate_dispositions=dispositions,
                distinct_factor_primes=len(prime_support), largest_factor_prime=max(prime_support))


def f4_certificate(N, L, t):
    assert t >= 2 and t % 2 == 0
    S = 2*t-3+4*((t-2)//3)
    w = -3*pow(4, (t-2)//2, N) % N
    # Exact intervals with common denominator 128; no root parity occurs.
    intervals = {
      "C": (14*N+8*S+82,23*N-4*S+1),
      "-A": (41*N+4*S+63,50*N-8*S-18),
      "A": (78*N+8*S+18,87*N-4*S-63),
      "-C": (105*N+4*S-1,114*N-8*S-82)}
    hits = {name:[128*w-lo, hi-128*w] for name,(lo,hi) in intervals.items()
            if lo <= 128*w <= hi}
    assert len(hits) == 1 and N >= 36*S+105 and t <= L//2-8
    return dict(N=N,L=L,t=t,S=S,w=w,method="four_column_all_history_interval",
                interval=next(iter(hits)),endpoint_margins_times_128=next(iter(hits.values())),
                local_size_margin=N-36*S-105,usable_start_margin=L//2-8-t,
                extinction_by=t+4,J_minus_1=L//2-3)


def root_certificate():
    N,L,t = 1781,204,90
    m=(N-9)//4
    S=2*t-3+4*((t-2)//3)
    w=-3*pow(4,-1,N)*pow(-2,t,N)%N
    root=5*pow(2,-1,N)%N
    assert t%2==0 and 7<=t<=L//2-4
    assert w == N-root == 888 and S == 293 < m-4 == 439
    return dict(N=N,L=L,t=t,S=S,w=w,signed_root="complemented",
                method="centered_even_root_barrier",required_survivor_memory=m-4,
                strict_memory_margin=m-4-S,extinction_by=t+1,J_minus_1=L//2-3)


def cover_failure_exclusions():
    unit_failures = [N for N in FAILURES if gcd(N,30)==1]
    assert unit_failures == [617093]
    nonunit = [dict(N=N,gcd_with_30=gcd(N,30)) for N in FAILURES if gcd(N,30)>1]
    N=617093
    verify_factorization(N,{43:1,113:1,127:1})
    assert pow(-2,7,43)==1 and (-2)%43!=1
    assert pow(-2,28,N)==1
    quotients={q:pow(-2,28//q,N) for q in (2,7)}
    assert quotients=={2:16384,7:16}
    assert pow(-2,14,N)==16384!=N-1
    r=3*pow(5,-1,113)%113
    assert pow(-2,28,113)==1 and pow(r,28,113)==112!=1
    return dict(failed_moduli=FAILURES, nonunit_exclusions=nonunit,
                sole_unit_failure=dict(N=N,factors={43:1,113:1,127:1},
                    exact_global_order=28,order_quotient_residues=quotients,
                    half_order_residue=16384,odd_local_order=dict(prime=43,order=7),
                    root_nonmembership=dict(prime=113,ratio=r,power=28,residue=112)),
                all_failures_nonqualifying=True,
                finite_cover_exhaustiveness_established_by_this_script=False)


def main():
    assert sha256((ROOT/BASELINE).read_bytes()).hexdigest()==BASELINE_HASH
    classification=classify_even_orders()
    certificates=[root_certificate()]+[
        f4_certificate(N,L,t) for (N,L,e),t in zip(EXPECTED[1:],TIMES[1:])]
    assert all(r["extinction_by"]<=r["J_minus_1"] for r in certificates)
    odd=json.loads((ROOT/"results/odd-pulse-residual-arithmetic-controls.json").read_text())
    assert sha256((ROOT/"results/odd-pulse-residual-arithmetic-controls.json").read_bytes()).hexdigest() == \
      "db141284d9fabfe3a565745352537cd5d25f8c4adb3a89976d2ad718b0e69eb0"
    odd_moduli=[r["N"] for r in odd["classification"]["accepted"]]
    assert set(odd_moduli).isdisjoint(r[0] for r in EXPECTED)
    combined=sorted(odd_moduli+[r[0] for r in EXPECTED])
    small=[N for N in combined if N<24037]
    assert len(combined)==36 and len(small)==21 and min(combined)==1781
    sources=[BASELINE,"docs/odd-pulse-finite-arithmetic-even-orders.md",
       "scripts/validate_odd_pulse_finite_arithmetic_even_orders.py",
       "docs/odd-pulse-short-memory-fatal-words.md",
       "docs/odd-pulse-four-column-paired-endpoints.md",
       "docs/odd-pulse-critical-root-cocycle.md",
       "docs/odd-pulse-centered-root-criterion.md",
       "docs/odd-pulse-local-phase-arithmetic.md",
       "docs/odd-prime-power-families.md",
       "docs/odd-pulse-residual-arithmetic.md",
       "results/odd-pulse-residual-arithmetic-controls.json",
       "docs/odd-pulse-residual-arithmetic-review.md"]
    report=dict(status="complete_even_bounded_orders_and_cover_arithmetic_exclusions_verified",
       baseline=BASELINE,baseline_sha256=BASELINE_HASH,
       classification=classification,extinction_certificates=certificates,
       finite_cover_failure_exclusions=cover_failure_exclusions(),
       combined_bounded_order_moduli=combined,complete_moduli_below_24037=small,
       local_f4_requires_root_parity=False,balanced_encounter_requires_odd_root=True,
       broad_modulus_scan_performed=False,historical_raw_frontiers_replayed=False,
       ordinary_lychrel_existence_asserted=False,
       source_sha256={p:sha256((ROOT/p).read_bytes()).hexdigest() for p in sources})
    (ROOT/"results/odd_pulse_finite_arithmetic_even_orders.json").write_text(
       json.dumps(report,indent=2,sort_keys=True)+"\n",encoding="utf-8")
    print(json.dumps(dict(status=report["status"],**classification["counts"],
       combined_bounded_order_moduli=36,complete_moduli_below_24037=21,
       nonqualifying_cover_failures=17)))


if __name__=="__main__":
    main()
