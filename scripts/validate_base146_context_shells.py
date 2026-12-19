"""Independent column arithmetic and finite obligations for the shell family."""

from hashlib import sha256
import json
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
B = 146


def number(word):
    assert word and all(type(d) is int and 0 <= d < B for d in word)
    return sum(d * B**i for i, d in enumerate(reversed(word)))


def core_step(word, raw):
    digits, result = list(reversed(word)), []
    width, carry = len(word), 0 if raw else 1
    for i in range(width + int(raw)):
        if raw:
            total = (digits[i] if i < width else 0) + (digits[width-i] if i else 0)
            total += (B-1 if i == 0 else 0) - int(i == width)
        else:
            total = digits[i] + digits[width-1-i]
        carry, digit = divmod(total + carry, B)
        result.append(digit)
    assert carry == 0, "core half-step exceeds or falls below its fixed width"
    return list(reversed(result))


def ordinary_step(word):
    digits, carry, result = list(reversed(word)), 0, []
    for i in range(len(word)):
        carry, digit = divmod(digits[i] + digits[-1-i] + carry, B)
        result.append(digit)
    if carry:
        result.append(carry)
    return list(reversed(result))


def check_outer(data):
    outer = data["outer_digits_most_first"]
    U, V, P, Q = (outer[name] for name in ("U", "V", "P", "Q"))
    assert list(map(len, (U, V, P, Q))) == [80, 79, 80, 80]
    u, v, p, t = map(number, (U, V, P, Q))
    assert [int(data["outer_values"][name]) for name in ("u", "v", "p", "t")] == [u, v, p, t]
    assert p == B**80 + B**79 - 1 - u
    assert (p-u-1) % B == 0 and 0 <= (p-u-1) // B < B**79
    assert p-u-1 == B * number(V[::-1])
    assert t-v == number(U[::-1])
    assert p + number(Q[::-1]) + 1 == B*(u+1)
    assert number(P[::-1]) + number(U[::-1]) == B**80
    assert (U[0], V[-1], P[0], Q[-1]) == (1, 143, 145, 144)
    assert data["outer_equations_verified"] == 4
    return outer


def check_context(data):
    pairs = data["context_phase_pairs"]
    assert len(pairs) == 5 and all(len(pair) == 2 for pair in pairs)
    assert all(len(word) == 7 for pair in pairs for word in pair)
    left, right = data["context_left"], data["context_right"]
    assert left == [36, 82, 112, 49, 55, 72] and right == [72, 55, 50, 111, 81, 37]
    assert pairs[0] == [left + [145], [0] + right]
    assert pairs[4] == [[145] + left, right + [0]]
    p = B**7
    for i, ((A, C), (following_A, following_C)) in enumerate(zip(pairs, pairs[1:])):
        a, c, ar, cr = map(number, (A, C, A[::-1], C[::-1]))
        next_a, next_c = map(number, (following_A, following_C))
        if i % 2 == 0:
            assert B*next_a == a+B*cr+1-p
            assert next_c == c+B*ar+(B-1)*(1-p)
        else:
            assert next_a == a+cr
            assert next_c == c+ar+1-p
    return pairs


def check(data):
    assert data["status"] == "explicit_two_parameter_base146_lychrel_family_certified" and data["base"] == B
    assert data["parameter_domains"] == {"r": "integer >= 0", "k": "integer >= 1", "independent": True}
    assert data["core_width_formula"] == "19+2r" and data["seed_width_formula"] == "178+2r+2k"
    assert data["return_identity"] == "T_146^4(A(r,k)) = A(r,k+1)"
    assert not any(data[name] for name in ("novelty_claimed", "distinct_numerical_orbits_claimed", "decimal_lychrel_claimed"))
    outer, pairs = check_outer(data), check_context(data)
    source = data["shortest_source_core_chain"]
    assert len(source) == 4 and source[0] == [36, 10, 92, 9, 37]
    for i, word in enumerate(source):
        target = source[i+1] if i < 3 else [145] + source[0] + [0]
        assert core_step(word, i % 2 == 0) == target
    r_values, k_values = [0, 1, 2, 5, 20], [1, 2, 7]
    assert data["sample_parameters"] == {"r": r_values, "k": k_values}
    assert [row["r"] for row in data["core_samples"]] == r_values
    core_map, core_checks = {}, 0
    for row in data["core_samples"]:
        r, words = row["r"], row["phase_words_most_first"]
        assert len(words) == 4
        for i, word in enumerate(words):
            L, R = ([145], [0]) if i % 2 == 0 else ([0], [145])
            assert word == pairs[i][0] + L*r + source[i] + R*r + pairs[i][1]
            target = words[i+1] if i < 3 else [145] + words[0] + [0]
            assert core_step(word, i % 2 == 0) == target
            core_checks += 1
        assert len(words[0]) == row["width"] == 19+2*r
        assert words[0] == data["context_left"] + [145]*(r+1) + source[0] + [0]*(r+1) + data["context_right"]
        core_map[r] = words
    U, V, P, Q = (outer[name] for name in ("U", "V", "P", "Q"))
    ordinary_checks, polynomial_checks, seen = 0, 0, set()
    u, v, p, t = map(number, (U, V, P, Q))
    ru, rv, rp, rt = map(number, (U[::-1], V[::-1], P[::-1], Q[::-1]))
    H, D = B**79, B**80
    expected_endpoints = [[1, 143], [145, 144], [1, 143], [145, 144]]
    assert data["nonpalindrome_endpoint_pairs"] == expected_endpoints
    for sample in data["samples"]:
        r, k = sample["r"], sample["k"]
        assert (r, k) not in seen and r in r_values and k in k_values
        seen.add((r, k))
        cores = core_map[r]
        words = sample["phase_words_most_first"]
        assert len(words) == 4
        for i, word in enumerate(words):
            expected = (U+[145]*k+cores[i]+[0]*k+V if i % 2 == 0
                        else P+[0]*(k-1)+cores[i]+[145]*(k-1)+Q)
            assert word == expected and len(word) == 178+2*r+2*k+int(i >= 2)
            assert [word[0], word[-1]] == expected_endpoints[i] and word != word[::-1]
        q = B**k
        for i in (0, 2):
            n = len(cores[i])
            x, z = number(cores[i]), number(cores[i+1])
            xr, zr = number(cores[i][::-1]), number(cores[i+1][::-1])
            assert number(words[i]) == (u+1)*B**n*H*q*q+(x-B**n)*H*q+v
            assert number(words[i+1]) == p*B**n*H*q*q+(z+1)*H*q+t-D
            assert number(words[i][::-1]) == rv*B**(n+80)*q*q+(xr+1)*D*q+ru-D
            assert number(words[i+1][::-1]) == (rt+1)*B**n*H*q*q+(zr-B**(n+1))*H*q+rp
            polynomial_checks += 4
        following = U + [145]*(k+1) + cores[0] + [0]*(k+1) + V
        assert sample["successor_seed_most_first"] == following
        for word, target in zip(words, words[1:]+[following]):
            assert ordinary_step(word) == target
            ordinary_checks += 1
    assert seen == {(r, k) for r in r_values for k in k_values}
    assert core_checks == data["core_transitions_checked"] == 20
    assert ordinary_checks == data["ordinary_transitions_checked"] == 60
    assert polynomial_checks == 120
    seed = data["first_seed"]
    assert (seed["r"], seed["k"], seed["digit_count"]) == (0, 1, 180)
    expected_seed = U + [145] + core_map[0][0] + [0] + V
    assert seed["digits_most_first"] == expected_seed and len(expected_seed) == 180
    assert int(seed["decimal_value"]) == number(expected_seed)
    return {"outer_identities_checked": 4, "context_update_identities_checked": 8,
            "context_closure_checked": True, "source_core_transitions_checked": 4,
            "sample_core_column_transitions_checked": core_checks,
            "ordinary_column_transitions_checked": ordinary_checks,
            "shell_value_and_reversal_polynomial_checks": polynomial_checks, "first_seed_digits": 180}


def main():
    path = ROOT / "results/base146_context_shell_families.json"
    data = json.loads(path.read_text())
    for source, digest in data["sources_sha256"].items():
        assert sha256((ROOT / source).read_bytes()).hexdigest() == digest
    checks = check(data)
    sources = ("scripts/validate_base146_context_shells.py", "results/base146_context_shell_families.json")
    result = {"status": "independent_base146_context_shell_family_checks_passed",
              "sources_sha256": {source: sha256((ROOT / source).read_bytes()).hexdigest() for source in sources},
              **checks,
              "scope": "Finite context/shell identities underwrite the documented all-parameter theorem; sampled full-word transitions independently audit implementation."}
    (ROOT / "results/base146_context_shell_validation.json").write_text(json.dumps(result, indent=2)+"\n")
    print(json.dumps(checks))


if __name__ == "__main__":
    main()
