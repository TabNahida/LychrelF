"""Independent integer identities and complete frozen-band conic reconstruction."""

import gzip
from hashlib import sha256
import json
from math import gcd
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
INPUT = "results/suffix_primitive_conics.json"


def mm(left, right):
    return [[sum(x*y for x, y in zip(row, col)) for col in zip(*right)] for row in left]


def transpose(matrix):
    return list(map(list, zip(*matrix)))


def determinant(a):
    if len(a) == 1:
        return a[0][0]
    return sum((-1)**j*x*determinant([row[:j]+row[j+1:] for row in a[1:]])
               for j, x in enumerate(a[0]))


def raw(form):
    a, c, d, e = form
    H = 4*a*a+2*a*c+4*c*c
    J, K = 15*d+2*a+8*c, 15*e-2*a-8*c
    return [8550, -6525, 1800, 240*(-76*J+29*K), 240*(29*J-16*K),
            256*(38*J*J-29*J*K+8*K*K)-3000*H]


def odd_part(value):
    value, order = abs(value), 0
    assert value
    while value % 2 == 0:
        value //= 2
        order += 1
    return value, order


def main():
    data = json.loads((ROOT/INPUT).read_text())
    assert data["status"] == "universal_primitive_suffix_conic_identities_certified"
    for path, expected in data["sources_sha256"].items():
        assert sha256((ROOT/path).read_bytes()).hexdigest() == expected, path
    p = data["proof_identities"]
    A, adj, M = p["row_transfer"], p["row_adjugate"], p["norm_matrix"]
    assert A == [[-3, -2], [2, -4]] and M == [[4, 1], [1, 4]]
    assert determinant(A) == p["row_determinant"] == 16
    assert mm(A, adj) == [[16, 0], [0, 16]]
    assert mm(mm(A, M), transpose(A)) == [[16*x for x in row] for row in M]
    assert p["initial_rows"] == {"odd": [-1, 4], "even": [-7, -2]}
    for parity, row in p["initial_rows"].items():
        assert gcd(*row) == 1 and row[0] % 2 == 1 and row[1] % 2 == 0
        assert mm(mm([row], M), transpose([row]))[0][0] == (60 if parity == "odd" else 240)
    assert mm(A, A) == [[-7*A[i][j]-16*(i == j) for j in range(2)] for i in range(2)]
    for row, expected in (([-1, 4], [30, -90]), ([-7, -2], [-30, 210])):
        assert [sum(x*y for x, y in zip(r, [2, 8])) for r in (row, mm([row], A)[0])] == expected
    initial = p["C_initial_coefficients_a_c_d"]
    assert initial == [[1, 10, 16], [9, 26, 64], [49, 170, 256]]
    differences = [[y-4*x for x, y in zip(initial[i], initial[i+1])] for i in range(2)]
    assert differences == p["difference_rows_L_M"]
    assert p["bezout_multiple"] == 512
    assert mm(p["bezout_matrix"], differences) == [[512, 0, 0], [0, 512, 0]]
    B = p["C_transfer"]
    assert B == [[0, 1, 0], [0, 0, 1], [64, 12, -3]]
    assert determinant(B) == p["C_transfer_determinant"] == 64
    assert all(sum(row) % 2 for row in B)
    assert p["raw_content"] == 225 and p["primitive_leading_coefficients"] == [38, -29, 8]
    assert gcd(8550, 6525, 1800) == 225 and 3600//225 == 16
    assert 3000*60//225 == 800 and 3000*15//225 == 200
    expanded = [38+29+8, -29*15-16*15, 8*15*15]
    assert expanded == p["substituted_Q_j2_ju_u2"]
    assert expanded == [75*x for x in p["quadratic_F_j2_ju_u2"]]
    assert [4, -36, 81+15] == [4*x for x in p["quadratic_F_j2_ju_u2"]]
    assert p["primitive_constant_F_coefficient"] == 256*75 == 19200
    assert p["primitive_constant_length_factors"] == {"odd": 800, "even": 200}
    assert p["primitive_constant_mod_three"] == 1 and p["universal_constant_divisor"] == 25
    assert 19200 % 3 == 0 and all((-x) % 3 == 1 and x % 25 == 0 for x in (800, 200))
    controls = data["finite_controls"]
    expected_controls = [(parity, k, d, u) for parity in ("odd", "even")
                         for k in range(parity == "even", 65)
                         for d, u in ((-31, -7), (-2, 0), (0, 0), (2, 1), (123, 19))]
    assert len(controls) == len(expected_controls) == 645
    for saved, (parity, k, d, u) in zip(controls, expected_controls):
        row = p["initial_rows"][parity]
        for _ in range(k-(parity == "even")):
            row = mm([row], A)[0]
        a, c = row
        form = [a, c, d, 15*u-d]
        assert (saved["parity"], saved["length"], saved["form"]) == (parity, k, form)
        coefficients = raw(form)
        assert gcd(*coefficients) == 225
        primitive = [value//225 for value in coefficients]
        result = saved["result"]
        assert primitive == result["primitive_conic_coefficients"]
        odd, order = odd_part(primitive[-1])
        assert (odd, order) == (result["primitive_odd_constant"], result["constant_two_valuation"])
        assert primitive[-1] % 3 == 1 and primitive[-1] % 25 == 0
        pairs = [[a+10*c+16*d, -2*a-4*c+16*form[3]],
                 [9*a+26*c+64*d, -18*a-52*c+64*form[3]],
                 [49*a+170*c+256*d, 30*a-84*c+256*form[3]]]
        assert result["initial_pairs"] == pairs
        assert result["row_gcd"] == gcd(a, c) == 1
        assert result["pair_common_factor"] == gcd(*(x for pair in pairs for x in pair)) == 1
        assert result["raw_conic_content"] == 225
        assert result["j"] == d+(2*a+8*c)//15 and result["u"] == u
        assert result["positive_quadratic"] == result["j"]**2-9*result["j"]*u+24*u*u
        triple = [pair[0] for pair in pairs]
        for _ in range(12):
            assert gcd(*triple) == 1
            triple = [triple[1], triple[2], 64*triple[0]+12*triple[1]-3*triple[2]]
    bands = json.loads(gzip.decompress((ROOT/"results/suffix_band_compression.json.gz").read_bytes()))
    rebuilt = []
    for batch in bands["batches"]:
        if batch["length"] != 5:
            continue
        digest, largest, count = sha256(), 0, 0
        a, c = batch["baseline"][:2]
        for d, e, _ in batch["rows"]:
            coefficients = raw((a, c, d, e))
            assert gcd(*coefficients) == 225
            odd, _ = odd_part(coefficients[-1]//225)
            digest.update((json.dumps([d, e, odd], separators=(",", ":"))+"\n").encode())
            largest, count = max(largest, odd), count+1
        rebuilt.append({"length": 5, "parity": batch["parity"], "forms": count,
                        "maximum_odd_constant": largest, "ordered_constants_digest": digest.hexdigest()})
    assert rebuilt == data["frozen_band_checks"] and sum(x["forms"] for x in rebuilt) == 537699
    assert data["all_suffix_lengths_classified"] is False
    sources = [INPUT, "scripts/validate_suffix_primitive_conics.py", *data["sources_sha256"]]
    report = {"status": "universal_primitive_suffix_conics_independently_verified",
              "imports_new_arithmetic_or_producer": False, "finite_controls": len(controls),
              "complete_frozen_band_forms": 537699, "frozen_band_checks": rebuilt,
              "proof_scope": "Integer matrix, Bezout, content, and quadratic identities plus induction; finite controls do not establish infinite behavior.",
              "sources_sha256": {path: sha256((ROOT/path).read_bytes()).hexdigest() for path in sources}}
    (ROOT/"results/suffix_primitive_conics_validation.json").write_text(json.dumps(report, indent=2)+"\n")
    print(json.dumps({k: v for k, v in report.items() if k != "sources_sha256"}))


if __name__ == "__main__":
    main()
