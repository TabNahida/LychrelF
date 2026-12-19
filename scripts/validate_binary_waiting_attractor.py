"""Independent carry, language, and full-integer audit of waiting two-cycles.

No package or producer module is imported. Column equations are enumerated
directly rather than using the producer's digit-free carry recurrence.
"""

from collections import deque
from hashlib import sha256
from itertools import product
import json
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
CHECKPOINT = "results/language_checkpoint_verification.json"
CHECKPOINT_SHA = "3187e9591786828b3adb47214accf26c649b581271426515879b8c96f607a444"
CERTIFICATE = "results/binary_waiting_attractor_certificate.json"


def digest(path):
    return sha256((ROOT/path).read_bytes()).hexdigest()


def preserve(record):
    count = 0
    for key, item in record.items():
        if key == "overview_documents_sha256":
            continue
        if key.endswith("sha256") and isinstance(item, dict):
            for path, expected in item.items():
                assert digest(path) == expected, path
                count += 1
        elif key.endswith("_sha256") and isinstance(item, str) and isinstance(record.get(key[:-7]), str):
            assert digest(record[key[:-7]]) == item, record[key[:-7]]
            count += 1
        elif isinstance(item, dict):
            count += preserve(item)
    return count


def initial_states():
    states = []
    for x, cr, dr, er in product((0, 1), repeat=4):
        cl, zl = divmod(x+1, 2)
        zr = x+cr-1
        dl, fl = divmod(zl+zr+1, 2)
        fr = zl+zr+dr
        el, yl = divmod(fl+1, 2)
        yr = fl+er-1
        if all(v in (0, 1) for v in (zr, fr, yr)) and yl+yr == 1:
            states.append((x, fr, cl, cr, dl, dr, el, er, 1, 0))
    return sorted(states)


def edges(state):
    p, t, cl, cr, dl, dr, el, er, hl, hr = state
    result = []
    for low, high, cnl, cnr, dnl, dnr, enl, enr, hnl, hnr in product((0, 1), repeat=10):
        zl, zr = low+high+cl-2*cnl, low+high+cnr-2*cr
        fl, fr = zl+zr+dl-2*dnl, zl+zr+dnr-2*dr
        yl, yr = fl+t+el-2*enl, fl+t+enr-2*er
        if not all(v in (0, 1) for v in (zl, zr, fl, fr, yl, yr)):
            continue
        if yl+yr+hl-2*hnl != p or yl+yr+hnr-2*hr != high:
            continue
        target = low, fr, cnl, cnr, dnl, dnr, enl, enr, hnl, hnr
        even = (low == high and cnl == cr and cnr == cl and dnl == dr
                and dnr == dl and enl == enr and hnl == hnr)
        result.append((target, low, high, even))
    return sorted(result)


def odd_center(s):
    p, t, cl, cr, dl, dr, el, er, hl, hr = s
    center_y = 2*t+el-2*er
    return cl == cr and dl == dr and center_y in (0, 1) and 2*center_y+hl-2*hr == p


def independent_nfa(certificate):
    starts = initial_states()
    queue, seen, graph = deque(starts), set(starts), {}
    while queue:
        s = queue.popleft()
        graph[s] = edges(s)
        for target, _, _, _ in graph[s]:
            if target not in seen:
                seen.add(target)
                queue.append(target)
    assert certificate["core_starts"] == [list(s) for s in starts]
    serialized = [{"state": s, "odd_center": odd_center(s), "edges": graph[s]} for s in sorted(graph)]
    assert json.loads(json.dumps(serialized)) == certificate["core_states"]
    ids = {s: i+2 for i, s in enumerate(sorted(graph))}
    rows = [[set() for _ in range(7)] for _ in range(len(graph)+2)]
    for s in starts:
        if s[0] == 1:
            rows[0][3].add(ids[s])
    for s, outgoing in graph.items():
        index = ids[s]
        if odd_center(s):
            rows[index][4].add(1)
        for target, low, high, even in outgoing:
            rows[index][low+2*high].add(ids[target])
            if even:
                rows[index][5+low].add(1)
    assert certificate["nfa"] == {
        "rows": [[sorted(t) for t in row] for row in rows], "starts": [0], "accepting": [1]}
    return rows, graph


def language_equivalence(nfa, dfa):
    rows, acc, start = dfa["rows"], set(dfa["accepting"]), dfa["start"]
    pending = deque([(frozenset({0}), start)])
    seen = set(pending)
    subsets = set()
    while pending:
        subset, state = pending.popleft()
        subsets.add(subset)
        assert (1 in subset) == (state in acc), (sorted(subset), state)
        for a in range(7):
            target = frozenset(t for s in subset for t in nfa[s][a])
            nxt = rows[state][a] if state >= 0 else -1
            pair = target, nxt
            if pair not in seen:
                seen.add(pair)
                pending.append(pair)
    return len(seen), len(subsets - {frozenset()})


def minimal_dfa(dfa):
    rows, acc, start = dfa["rows"], set(dfa["accepting"]), dfa["start"]
    n = len(rows)
    assert all(len(row) == 7 and all(type(t) is int and -1 <= t < n for t in row) for row in rows)
    reach, queue = {start}, deque([start])
    while queue:
        for t in rows[queue.popleft()]:
            if t >= 0 and t not in reach:
                reach.add(t)
                queue.append(t)
    assert len(reach) == n
    good = set(acc)
    while True:
        more = good | {i for i, row in enumerate(rows) if any(t in good for t in row)}
        if more == good:
            break
        good = more
    assert len(good) == n
    all_states = [-1] + list(range(n))
    marked = {(a, b) for a in all_states for b in all_states if a < b and ((a in acc) != (b in acc))}
    while True:
        more = set(marked)
        for a in all_states:
            for b in all_states:
                if a >= b or (a, b) in marked:
                    continue
                for letter in range(7):
                    x = rows[a][letter] if a >= 0 else -1
                    y = rows[b][letter] if b >= 0 else -1
                    if tuple(sorted((x, y))) in marked:
                        more.add((a, b))
                        break
        if more == marked:
            break
        marked = more
    assert len(marked) == n*(n+1)//2
    return len(marked)


def accepts(dfa, value, width, padded=False):
    row, acc, state = dfa["rows"], set(dfa["accepting"]), dfa["start"]
    for i in range(width//2):
        a = ((value >> i) & 1) + 2*((value >> (width-1-i)) & 1)
        if padded and state == dfa["start"] and a == 2:
            continue
        state = row[state][a]
        if state < 0:
            return False
    terminal = 4 if width % 2 == 0 else 5+((value >> (width//2)) & 1)
    return row[state][terminal] in acc


def waiting(value, width):
    bits = [(value >> i) & 1 for i in range(width)]
    first, carry = [], 0
    for x, y in zip(bits, bits[::-1]):
        total = x+y+carry
        first.append(total % 2)
        carry = total//2
    if carry != 1:
        return None
    second, carry = [], 1
    for x, y in zip(first, first[::-1]):
        total = x+y+carry
        second.append(total % 2)
        carry = total//2
    if carry != 0:
        return None
    return sum(x*2**i for i, x in enumerate(second)) + 2**width, width+1


def return_control(row, dfa):
    x, n = row["input"]
    first = waiting(x, n)
    assert first is not None and list(first) == row["first"]
    second = waiting(*first)
    assert second == (2**(n+1)+2*x, n+2) and list(second) == row["second"]
    assert accepts(dfa, x, n)
    for w in (3, 7, 20):
        exterior = 2**w
        original = (3*exterior//4-1)*exterior*2**n + x*exterior
        value = original
        for _ in range(4):
            word = bin(value)[2:]
            assert word != word[::-1]
            value += int(word[::-1], 2)
        expected = (3*exterior//4-1)*exterior*2**(n+2) + second[0]*exterior
        assert value == expected


def main():
    assert digest(CHECKPOINT) == CHECKPOINT_SHA
    assert preserve(json.loads((ROOT/CHECKPOINT).read_text())) == 901
    cert = json.loads((ROOT/CERTIFICATE).read_text())
    assert cert["checkpoint"] == CHECKPOINT and cert["checkpoint_sha256"] == CHECKPOINT_SHA
    assert cert["preserved_non_overview_bindings"] == 901
    for path, expected in cert["sources_sha256"].items():
        assert digest(path) == expected, path
    assert cert["language_complete_at_every_finite_width"]
    for field in ("all_infinite_waits_classified", "all_normalized_periods_classified",
                  "repaired_four_phase_closure_proved", "new_ordinary_lychrel_family_claimed"):
        assert cert[field] is False
    nfa, graph = independent_nfa(cert)
    dfa = cert["dfa"]
    products, subsets = language_equivalence(nfa, dfa)
    distinguished = minimal_dfa(dfa)
    assert cert["counts"] == {"core_states": len(graph), "core_edges": sum(map(len, graph.values())),
                              "nfa_states": len(nfa), "reachable_subsets": subsets,
                              "dfa_states": len(dfa["rows"])}
    q = dfa["rows"][dfa["start"]][3]
    assert q == cert["branching_state"]
    for row, high in zip(cert["branching_loops"], ("0011001", "1100001")):
        letters = row["letters"]
        assert "".join(str(a//2) for a in letters) == high
        assert "".join(str(a % 2) for a in letters) == "0000101"
        state, path = q, [q]
        for a in letters:
            state = dfa["rows"][state][a]
            assert state >= 0
            path.append(state)
        assert path == row["state_path"] and state == q
    assert len(cert["branching_loops"]) == 2 and dfa["rows"][q][5] in dfa["accepting"]
    arithmetic = 0
    actual_counts = []
    for n in range(13):
        count = 0
        for x in range(2**n):
            first = waiting(x, n)
            second = waiting(*first) if first is not None else None
            exact = second == (2**(n+1)+2*x, n+2)
            assert accepts(dfa, x, n, True) == exact, (x, n)
            normalized = n >= 2 and x % 2 == 1 and x >= 2**(n-1)
            assert accepts(dfa, x, n) == (exact and normalized), (x, n)
            count += exact and normalized
            arithmetic += 1
        actual_counts.append([n, count])
    assert cert["normalized_member_counts_by_width"][:13] == actual_counts
    # Independently count widths by NFA subsets, without using the saved DFA.
    for width, expected in cert["normalized_member_counts_by_width"]:
        mass = {frozenset({0}): 1}
        for _ in range(width//2):
            nxt = {}
            for sub, count in mass.items():
                for a in range(4):
                    target = frozenset(t for s in sub for t in nfa[s][a])
                    if target:
                        nxt[target] = nxt.get(target, 0) + count
            mass = nxt
        count = sum(number for sub, number in mass.items()
                    for a in ((5, 6) if width % 2 else (4,))
                    if any(1 in nfa[s][a] for s in sub))
        assert count == expected
    old = json.loads((ROOT/"results/binary_waiting_loops_certificate.json").read_text())
    expected_members = [member for cycle in old["classification"]["cycles"] for member in cycle]
    expected_members += [[12448819, 24], [5043233, 23]]
    assert [row["input"] for row in cert["known_cycle_controls"]] == expected_members
    for row in cert["known_cycle_controls"]:
        return_control(row, dfa)
    choices = [bits for r in range(8) for bits in product((0, 1), repeat=r)]
    for r in (16, 32, 64):
        choices.extend(((0,)*r, (1,)*r, tuple(i % 2 for i in range(r))))
    assert [row["choices"] for row in cert["branching_controls"]] == [list(bits) for bits in choices]
    for row in cert["branching_controls"]:
        bits = row["choices"]
        word = "1" + "".join(("0011001", "1100001")[b] for b in bits) + "0" + "1010000"*len(bits) + "1"
        assert row["input"] == [int(word, 2), len(word)]
        return_control(row, dfa)
    assert len(cert["known_cycle_controls"]) == 20
    assert [12448819, 24] in [r["input"] for r in cert["known_cycle_controls"]]
    assert [5043233, 23] in [r["input"] for r in cert["known_cycle_controls"]]
    report = {"status": "two_cycle_waiting_language_independently_verified",
              "checkpoint": CHECKPOINT, "checkpoint_sha256": CHECKPOINT_SHA,
              "preserved_non_overview_bindings": 901, "certificate": CERTIFICATE,
              "certificate_sha256": digest(CERTIFICATE), "counts": cert["counts"],
              "nfa_dfa_equivalence_product_states": products,
              "distinguished_state_pairs_including_sink": distinguished,
              "exhaustive_initial_width": 12, "arithmetic_inputs_checked": arithmetic,
              "known_cycle_members_checked": len(cert["known_cycle_controls"]),
              "branching_controls_checked": len(cert["branching_controls"]),
              "full_integer_four_step_controls": 3*(len(cert["known_cycle_controls"])+len(cert["branching_controls"])),
              "independent_validator_imports_package_code": False,
              "all_infinite_waits_classified": False,
              "sources_sha256": {**cert["sources_sha256"],
                                  "scripts/validate_binary_waiting_attractor.py": digest("scripts/validate_binary_waiting_attractor.py")}}
    (ROOT/"results/binary_waiting_attractor_validation.json").write_text(json.dumps(report, indent=2)+"\n")
    print(json.dumps({k: v for k, v in report.items() if k != "sources_sha256"}))


if __name__ == "__main__":
    main()
