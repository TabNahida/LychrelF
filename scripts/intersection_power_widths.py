"""Width-indexed restrictions in base 16a for all powers of two a.

Each string pair gives the digits at a = 1 and the increments per unit
of a. The alphabet is hexadecimal with G = 16. The low half of a core is
zero, while the displayed half includes its middle digit if the width is
odd. One repeated doubling stage is inserted for each doubling of a.
"""
from __future__ import annotations

from dataclasses import dataclass

ALPHABET = "0123456789ABCDEFG"


@dataclass(frozen=True)
class Table:
    name: str
    phase: int
    steps: int
    growth: int
    outside: tuple
    centres: dict

    @property
    def stride(self):
        return 2*len(self.outside[1][0])


TABLES = (
    Table("odd", 9, 10, 4, (
        ("D4E484", "E4F494"),
        ("A8446884", "B8547894"),
        ("A80C2884", "B81C3894"),
        ("00404000", "00404000"),
        ("00080000", "00080000"),
    ), {
        1: ("A4D2F2B20D1", "B4E2G2C20E1"),
        3: ("A84C5C1D1F690E2E3A36", "B85C6C2D2F791E3E4A46"),
        5: ("A884A4D4D00D1", "B894B4E4E00E1"),
        7: ("A84C5C1D1F69690E2E3A36", "B85C6C2D2F79791E3E4A46"),
        9: ("A884A4D2F2B20D1", "B894B4E2G2C20E1"),
        11: ("A884A84C5C1D1F690E2E3A36", "B894B85C6C2D2F791E3E4A46"),
        13: ("A4D4D00D1", "B4E4E00E1"),
        15: ("A884A84C5C1D1F69690E2E3A36", "B894B85C6C2D2F79791E3E4A46"),
    }),
    Table("even", 2, 8, 3, (
        ("65AD2", "0GG00"),
        ("59625AD2", "GG00GG00"),
        ("3F045AD2", "GG00GG00"),
        ("20600000", "00000000"),
        ("06020000", "00000000"),
    ), {
        2: ("7E5096FA189F", "GG00G0GG00GG"),
        6: ("5E1A9F", "GG00GG"),
        10: ("5A9A3E5096FA189F", "GG00GG00G0GG00GG"),
        14: ("5A9A1E1A9F", "GG00GG00GG"),
    }),
    Table("four", 8, 12, 5, (
        ("C7A120E0E52DA9E2E31E7D2", "D7B120F0F53DBAE3E41F7E2"),
        ("853582D7A4A7D2", "954592E7B4B7E2"),
        ("81B182D7A4A7D2", "91C192E7B4B7E2"),
        ("04040000000000", "04040000000000"),
        ("00800000000000", "00800000000000"),
    ), {
        0: ("89395AF095D286FE4B0", "99496AG0A5E296GF4C0"),
        4: ("89395AF0920B7BEB3C16F", "99496AG0A20C7CFB4C26G"),
        8: ("893982D7A4A79EB96483F25", "994992E7B4B7AFBB5584F35"),
        12: ("85A895921D1", "95B8A5A21E1"),
        16: ("893982D7A57A2AD3901F1E67C34", "994992E7B58A3AE3A01G1F68C44"),
        20: ("81EB0294B373FFD", "91FB11B3D283GGE"),
        24: ("89395AF0991E0E77B", "99496AG0A92E1E87C"),
    }),
)


def model(b, table, residue, encoding):
    if b < 16 or b & (b-1):
        raise ValueError("power of two >= 16 required")

    def read(pair):
        return tuple(ALPHABET.index(x)+(b//16-1)*ALPHABET.index(y)
                     for x, y in zip(*pair, strict=True))

    p, x, y, u, v = map(read, table.outside)
    half = read(table.centres[residue])
    centre = half+(0,)*(len(half)-residue % 2)
    width = 2*len(p)+len(centre)
    if width % table.stride != residue:
        raise ValueError("wrong initial width")
    k = (width+table.growth-7)//2
    return encoding(table.steps+b.bit_length()-5, p, (x, y), (u, v), centre, k)


def at_width(b, d, encoding):
    table, = (t for t in TABLES if d % t.stride in t.centres)
    return model(b, table, d % table.stride, encoding)


def limits(encoding):
    threshold = max(model(16, t, r, encoding).width-t.stride+1 for t in TABLES for r in t.centres)
    return threshold, max(t.stride for t in TABLES)


def interpolate(left, right, next_time=None):
    # Static rows are read at a=1,2. For the repeated row take
    # (a,t)=(4,1),(8,1),(4,2). The kernel proves the identities and
    # digit inequalities for every parameter, independently of this fit.
    if isinstance(left, int):
        unit = 1 if next_time is None else 4
        u, rem = divmod(right-left, unit)
        if rem:
            raise ValueError("non-integral coefficient")
        v = 0 if next_time is None else next_time-left
        w = left-u*unit-v
        if u == v == 0 and w >= 0:
            return str(w)
        if u == 16 and v == 0 and w < 0:
            return f"base-{-w}"
        return f"⟨{u},{v},{w}⟩"
    if next_time is None:
        next_time = [None]*len(left)
    return tuple(interpolate(*p) for p in zip(left, right, next_time, strict=True))


def frames(t, r, encoding, trace):
    def capture(b):
        rows, carries = trace(b, model(b, t, r, encoding))
        return rows, [(int(x > 1), u, v, f) for x, u, v, f in carries]

    (a, s), (b, z), (c, q), (d, _) = map(capture, (16, 32, 64, 128))
    i = t.phase
    fixed = {f"f{j}": interpolate(a[j], b[j+int(j >= i)]) for j in range(t.steps)}
    fixed["run"] = interpolate(c[i], d[i], c[i+1])
    moves = [interpolate(x, y) for x, y in zip(s, z[:i-1]+z[i:], strict=True)]
    # The transition bypassing the loop is needed only at a = 1.
    moves[i-1] = interpolate(s[i-1], s[i-1])
    moves.extend(interpolate(x, x) for x in (z[i-1], q[i], z[i]))
    return fixed, ["⟨"+",".join(("true" if g == "1" else "false", u, v, f))+"⟩"
                   for g, u, v, f in moves]


def word(w):
    return "["+",".join(w)+"]"


def frame_def(key, parts):
    def pair(p):
        return "⟨"+",".join(map(word, p))+"⟩"

    ends, tiles, _ = parts
    if len(set(tiles)) == 1:
        code = "fun _ => "+pair(tiles[0])
    else:
        code = "bits "+"\n         ".join(map(pair, tiles))
    return f"def {key} (c : List L) : Frame :=\n  ⟨{pair(ends)},\n   {code},c⟩\n\n"


def proof(t, r, m, rows, moves):
    n, k, h = len(m.prefix), len(m.core), m.size
    u, v = n-2, m.parameter-n+2
    label = "r"+str(r)
    code = f"namespace {label}\n"
    for key, (_, _, core) in rows.items():
        code += f"def {key} : Frame := row_{key} {word(core)}\n"
    code += f"""
theorem verified {{a j : Nat}} (ha : 1 < 16*a) (eq : a = 2^j) :
    Uniform ha {n} {k} {h} := by
  refine plan f0 f1 {moves[0]} {u} {v} (by decide +kernel)
    (by decide +kernel) ?_ ?_ rfl rfl ?_
  · have bad := Ends.different ha (x:=f1.tile (true,true)) (by decide +kernel) (valid ha)
    refine ⟨rfl,rfl,?_⟩
    rintro ⟨x,y⟩
    cases x <;> cases y
    · exact iff_of_true rfl (by decide)
    · exact iff_of_true rfl (by decide)
    · exact iff_of_true rfl (by decide)
    · exact iff_of_false bad (fun he => he rfl)
  · refine ⟨rfl,rfl,?_⟩
    rintro ⟨x,y⟩
    cases x <;> cases y <;> exact ⟨rfl,rfl,rfl,rfl⟩
  · """
    links = []
    for i in range(1, t.steps-1):
        if i+1 == t.phase:
            chain = " ".join([moves[i], *moves[-3:]])
            links.append(f"refine loop eq run f{i+1} {chain}\n"
                         "      (by decide +kernel) (by decide +kernel) (by decide +kernel)\n"
                         "      (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_")
        else:
            links.append(f"refine more {moves[i]} f{i+1} (by decide +kernel) (by decide +kernel) ?_")
    links.append(f"exact finish {moves[t.steps-1]} (by decide +kernel)")
    return code+"\n    ".join(links)+f"\nend {label}\n\n"


def source(encoding, trace):
    threshold, stride = limits(encoding)
    code = """import AffineWidth

/-!
Every sufficiently large width in base 16 times a power of two.
Each branch is indexed by the residue of the full input length.
-/
namespace WidthPowers
open Coded Intersection AffineRows AffineWidth
set_option maxHeartbeats 10000000
set_option maxRecDepth 16000

"""
    for t in TABLES:
        code += f"namespace {t.name}\n\n"
        shared = None
        for r in t.centres:
            rows, moves = frames(t, r, encoding, trace)
            outer = "".join(frame_def("row_"+key, x) for key, x in rows.items())
            if shared is None:
                shared = outer
                code += shared
            if shared != outer:
                raise ValueError("nonuniform exteriors")
            code += proof(t, r, model(16, t, r, encoding), rows, moves)
        code += f"end {t.name}\n\n"
    code += f"""theorem widths {{a j : Nat}} (ha : 1 < 16*a) (eq : a = 2^j)
    (d : Nat) (hd : {threshold} ≤ d) :
    AtWidth ha d ((d-{threshold})/{stride}) := by
"""
    # Split the three families before taking residues. This avoids
    # expanding a common modulus for strides 16 and 28.
    for i, t in enumerate(TABLES):
        condition = ("d%2 = 1", "d%4 = 2", "d%4 = 0")[i]
        if i < 2:
            code += f"  by_cases b{i} : {condition}\n"
        cases = " ∨ ".join(f"d%{t.stride} = {r}" for r in t.centres)
        branches = " | ".join("rem" for _ in t.centres)
        indent = "    " if i < 2 else "  "
        code += ("  · " if i < 2 else "  ")+f"have split : {cases} := by omega\n"
        code += indent+f"rcases split with {branches}\n"
        for r in t.centres:
            w = model(16, t, r, encoding).width
            code += (indent+f"· exact Uniform.width (m:=(d-{w})/{t.stride}) eq "
                     f"({t.name}.r{r}.verified ha eq) (by omega) (by omega)\n")
    return code+"""
#print axioms WidthPowers.widths
end WidthPowers
"""
