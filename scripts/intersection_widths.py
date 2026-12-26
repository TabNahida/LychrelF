"""Families indexed by the residue of the full input width.

For each parity, the input blocks and the exterior are common to all
residues. Only a short core and the target parameter change.
"""
from dataclasses import replace

# In each list the index is half the residue, rounded down. A word
# encodes its nonzero-padded half, including the middle for odd widths.
ODD = {
    2: (10, ["100110110", "0100110110", "01010011010", "010000110110",
             "0100111110000", "01010011010110", "010100110110000", "0110110",
             "01001101111110000"]),
    4: (7, ["020220221", "0120120221", "02022030221", "012012030221",
            "0120020220221", "120221", "012002022030221", "12030221"]),
    8: (16, ["7607070715647051", "20233077463353413", "107401535645563413",
             "1211717627561647051", "10740153353511227051", "107401537070445563413",
             "76070715647051", "760722112213413"]),
}

EVEN = {
    2: (7, ["00101011", "001000101", "0001000101", "00010000101", "000100001011",
            "0001000010101", "00010000101011", "000100001010101", "0001000001111101",
            "00010000101010101", "000100001010101011", "0001000010101010101",
            "00010000011111000101", "00100", "000100", "0010101"]),
    4: (11, ["2011", "20110", "011011", "0102202", "01022011", "010220110", "0102011011", "202"]),
    8: (10, ["453412131705070737", "4222705070737", "02324534121317050737",
             "023242227050737", "4534121317050737", "42227050737"]),
}

# Even-width blocks use a different path to the power-of-two family.
BLOCKS = {
    2: (8, "10111001", ("0010001011011001", "0010011011011001"),
        ("0000000000000000", "0000010000000000")),
    4: (10, "303332201102", ("01101102", "01131102"), ("00000000", "00030000")),
    8: (9, "407270305262", ("510232", "505352"), ("010000", "005120")),
}


def family(b, odd, default, fixed):
    if not odd:
        default = fixed(*BLOCKS[b], "", "", 0)
    offset, cores = (ODD if odd else EVEN)[b]
    if len(cores) != default.size:
        raise ValueError("wrong number of core residues")
    for j, text in enumerate(cores):
        k = len(text)-int(odd)
        code = replace(default, core=tuple(map(int, text))+(0,)*k, parameter=k+offset)
        if code.width % (2*code.size) != 2*j+int(odd):
            raise ValueError("wrong width residue")
        yield code


def limits(groups):
    threshold = max(z.width-2*z.size+1 for group in groups for z in group)
    stride = max(2*group[0].size for group in groups)
    return threshold, stride


def source(b, groups, trace, cycle=None):
    def word(items):
        return "["+",".join(map(str, items))+"]"

    def pair(x):
        return "⟨"+",".join(map(word, x))+"⟩"

    def term(items):
        return "⟨"+",".join(map(str, items))+"⟩"

    base = "WidthBase"+str(b)
    theorem = f"""import {"WidthRuns" if cycle else "IntersectionWidth"}

/-!
All sufficiently large input widths in base {b}. Within each parity
only the cores and the length of the final run depend on the residue.
-/
namespace {base}
open Coded Intersection
set_option maxHeartbeats 4000000
set_option maxRecDepth 8000

def blocks (a b c d : Pair {b}) (t : Bit) :=
  if t.1 then (if t.2 then d else c) else (if t.2 then b else a)

"""
    threshold, stride = limits(groups)
    for parity, group in enumerate(groups):
        tag = "odd" if parity else "even"
        model = group[0]
        n, h, d = len(model.prefix), model.size, model.steps
        rows, co = trace(b, model)
        for i, (ends, tiles, _) in enumerate(rows[:-1]):
            theorem += (f"def {tag}{i} (c : Word {b}) : Row {b} :=\n  ⟨"+pair(ends)+",\n    blocks "
                        +"\n           ".join(map(pair, tiles))+", c⟩\n\n")
        args = " ".join(f"c{i}" for i in range(d))
        tail = ",\n    ".join(f"({term(co[i])},{tag}{i+1} c{i+1})" for i in range(1, d-1))
        u = 0 if cycle else n-2
        theorem += f"""def {tag} (v : Nat) ({args} : Word {b}) : Plan {b} :=
  ⟨{tag}0 c0, {tag}1 c1, {term(co[0])},
   [{tail}], {term(co[-1])}, {u},v,{h}⟩

"""
        for j, code in enumerate(group):
            actual, coeffs = trace(b, code)
            if coeffs != co or any(y[:2] != x[:2] for x, y in zip(rows, actual)):
                raise ValueError("incompatible fixed rows")
            args = "\n    ".join(word(x[2]) for x in actual[:-1])
            theorem += f"""def {tag}Plan{j} : Plan {b} :=
  {tag} {0 if cycle else code.parameter-u}
    {args}

"""
            claim = f"WidePlan (by decide) {tag}Plan{j}"
            if cycle:
                ends, blocks, mid = actual[-1]
                l, r = blocks[0][0][0], blocks[0][1][0]
                phases, g = cycle(b, n, h, code)
                chain = ",\n    ".join(map(term, phases[1:]))
                cap = f"{tag}Cap{j}"
                theorem += f"""def {cap} : SetRuns.Cap {b} :=
  ⟨{pair(ends)}, {word(mid)}, {l}, {r}, {h}, {(n-1).bit_length()}, {(len(mid)-1).bit_length()}⟩

def {tag}Phases{j} : List RunCertificate.Row :=
  [{chain}]

theorem {tag}Cycle{j} :
    RunCertificate.chain {b} {g} {cap}.first {cap}.first {tag}Phases{j} = true := by
  decide +kernel

"""
                claim = f"WideCap {tag}Plan{j} {cap}"
            theorem += f"""theorem {tag}Check{j} : {claim} {n} {len(code.core)} {h} := by
  decide +kernel

"""
        cases = " ∨ ".join(f"d%{2*h} = {parity+2*i}" for i in range(h))
        branches = " | ".join(["eq"] * h)
        theorem += f"""theorem {tag}Width (d : Nat) (hd : {threshold} ≤ d) (parity : d%2 = {parity}) :
    AtWidth (b:={b}) (by decide) d ((d-{threshold})/{stride}) := by
  have rem : {cases} := by omega
  rcases rem with {branches}
"""
        for j, code in enumerate(group):
            rule = "WideCap.width" if cycle else f"WidePlan.width (j:={b.bit_length()-2})"
            check = f"{tag}Check{j} {tag}Cycle{j}" if cycle else f"rfl {tag}Check{j}"
            theorem += (f"  · exact {rule} "
                        f"(m:=(d-{code.width})/{2*h}) {check} (by omega) (by omega)\n")
        theorem += "\n"

    return theorem + f"""theorem widths (d : Nat) (hd : {threshold} ≤ d) :
    AtWidth (b:={b}) (by decide) d ((d-{threshold})/{stride}) := by
  by_cases h : d%2 = 0
  · exact evenWidth d hd h
  · exact oddWidth d hd (by omega)

#print axioms {base}.widths
end {base}
"""
