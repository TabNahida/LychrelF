"""Build the carry-aware base-13 certificate, one core per width residue."""

# Exterior length 60 on both sides. The two blocks for each bit have
# combined length 12. These core lengths represent all residues mod 12.
CORES = (
    "859BA4290577000000000000", "4",
    "763AC214067800000000000000", "7B6B6C150000000",
    "763AC21406782800000000000000", "7B300",
    "763AC2140671381000000000000000", "7B6B6B6C15000000000",
    "763AC214473B458C0000000000000000", "7B6B30000",
    "859BA42905700000000000", "7B6C1500000",
)


def source(examples):
    def word(items):
        return "["+",".join(map(str, items))+"]"

    def pair(x):
        return "⟨"+",".join(map(word, x))+"⟩"

    result = """import SetThirteen

/-!
One core per residue modulo twelve. At the sixth step, a bit passed
from the preceding tile selects the first high and last low digit.
The state resets after this step. All twelve choices use the same
exterior words and the same two input blocks on either side.
-/
namespace SetBase13
open Intersection Coded SetThirteen
set_option maxHeartbeats 4000000
set_option maxRecDepth 8000

def blocks (a b c d : Pair 13) (t : Bit) :=
  if t.1 then (if t.2 then d else c) else (if t.2 then b else a)

"""
    common = examples[1][0]
    for i, (ends, tiles, _) in enumerate(common):
        if i == 6:
            result += f"""def row6 (a b : Word 13) : CarryRow 13 :=
  ⟨{pair(ends)},
   fun s t => match s, t.1 != t.2 with
    | false, false => ⟨[8,9,8,8,8,7],[9,8,8,8,7,8]⟩
    | false, true  => ⟨[9,8,7,8,9,8],[8,7,8,9,8,7]⟩
    | true, false  => ⟨[7,9,8,8,8,7],[9,8,8,8,7,9]⟩
    | true, true   => ⟨[8,8,7,8,9,8],[8,7,8,9,8,8]⟩,
   fun s => if s then b else a,
   fun _ t => t.1 != t.2⟩

"""
        elif i == 10:
            result += f"""def endcap (k : Nat) (depth : Nat) : SetRuns.Cap 13 :=
  ⟨{pair(ends)},List.replicate k 8,8,8,6,6,depth⟩

"""
        else:
            result += (f"def row{i} (c : Word 13) : Row 13 :=\n  ⟨"+pair(ends)+",\n    blocks "
                       +"\n           ".join(map(pair, tiles))+", c⟩\n\n")

    for j, (frames, phases, alternate) in enumerate(examples):
        def row(i):
            return f"row{i} {word(frames[i][2])}"

        def term(items):
            return "⟨"+",".join(map(str, items))+"⟩"

        k = len(CORES[j])
        period = ",\n   ".join(map(term, phases[1:]))
        result += f"""def data{j} : Data :=
  ⟨⟨{row(0)}, {row(1)}, ⟨1,0,0,0⟩,
    [(⟨1,0,0,1⟩,{row(2)}),
     (⟨1,0,1,0⟩,{row(3)}),
     (⟨13,2,0,0⟩,{row(4)})], ⟨1,0,0,0⟩,0,0,6⟩,
   {row(5)},
   {row(6)} {word(alternate)},
   {row(7)},
   {row(8)},
   {row(9)},
   endcap {k+3} {(k+2).bit_length()},
   [{period}]⟩

theorem checked{j} : Good data{j} {k} := by decide +kernel

"""

    residues = " ∨ ".join(f"d%12 = {i}" for i in range(len(CORES)))
    branches = " | ".join(["eq"] * len(CORES))
    result += f"""theorem cut : Restriction hb 60 61 6 := (cuts checked1).1

theorem difference : Diagonal hb 60 61 6 := (cuts checked1).2

theorem languages :
    ¬Regular 13 (Lychrel hb) ∧ ¬Regular 13 (VanLandingham.Lychrel 13) := nonregular cut

theorem widths (d : Nat) (hd : 141 ≤ d) :
    ∃ l r m : Nat, l + r + 12*m = d ∧ l ≤ r ∧ r ≤ l+1 ∧ (d-141)/12 ≤ m ∧
      Restriction hb l r 6 ∧ Diagonal hb l r 6 := by
  have rem : {residues} := by omega
  rcases rem with {branches}
"""
    for j, core in enumerate(CORES):
        width = 120 + len(core)
        result += (f"  · exact ⟨{width//2},{width-width//2},(d-{width})/12,"
                   f"by omega,by decide,by decide,by omega,cuts checked{j}⟩\n")

    return result+"""
theorem states {P : Nat → Prop} (which : P = Lychrel hb ∨ P = VanLandingham.Lychrel 13)
    {n d : Nat} (hd : 141 ≤ d) (a : Machine 13 n) (ok : a.correctAt P d) :
    2^((d-141)/12) ≤ n := by
  obtain ⟨l,r,m,eq,_,_,le,restriction,_⟩ := widths d hd
  subst d
  exact Nat.le_trans (Nat.pow_le_pow_right (by decide) le)
    (Intersection.states (m:=m) restriction which a ok)

#print axioms SetBase13.cut
#print axioms SetBase13.difference
#print axioms SetBase13.languages
#print axioms SetBase13.widths
#print axioms SetBase13.states
end SetBase13
"""
