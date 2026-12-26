import PackedDigits

/-!
Reuse the polynomial checker. Here the x, z and y fields of the input
contain packed digits. No digit of an untrusted certificate may overflow
a base-b slot. The explicit bounds on decoded widths check the padding.
-/
namespace PackedRuns
open Coded RunCertificate PackedDigits

def read (b u : Nat) (a : Row) : Row :=
  {a with x := convert false a.d u b a.x, y := convert false a.d u b a.y,
          z := convert false a.e u b a.z}

def revBlock (b u d w x : Nat) := convert true d u b x / b^(2^d-w)

def flip (b u : Nat) (a : Row) : Row :=
  ⟨a.w,a.d,a.l,a.e,revBlock b u a.d a.w a.y,a.s,
    revBlock b u a.e a.l a.z,a.r,revBlock b u a.d a.w a.x⟩

def inside (b u : Nat) (a : Row) :=
  fits u b a.d a.x && fits u b a.d a.y && fits u b a.e a.z

def step (b u h : Nat) (a t : Row) : Bool :=
  let p := read b u a
  let q := flip b u a
  inside b u a &&
  decide (0 < p.w ∧ p.w ≤ 2^p.d ∧ p.l ≤ 2^p.e ∧
     b^(p.w-1) ≤ p.x ∧ p.x < b^p.w ∧ p.z < b^p.l ∧ p.y < b^p.w ∧
     p.r < b ∧ p.s < b ∧ p.x ≠ q.x) &&
  decide ((p.poly b).plus (q.poly b) = ((read b u t).poly b).shift b h)

def test (b u h : Nat) (first : Row) : Row → List Row → Bool
  | x, [] => step b u h x first
  | x, y :: rest => step b u 0 x y && test b u h first y rest

variable {b u h : Nat} {a t first : Row} {xs : List Row}

theorem turn (hb : 1 < b) (le : b ≤ 2^u) (ok : inside b u a = true) :
    (read b u a).turn b = flip b u a := by
  simp only [inside, Bool.and_eq_true] at ok
  simp only [Row.turn,read,flip,revBlock,fixedReverse,
    (convert_correct hb le ok.1.1).2, (convert_correct hb le ok.1.2).2,
    (convert_correct hb le ok.2).2]

theorem accepted (hb : 1 < b) (le : b ≤ 2^u) (ok : step b u h a t = true) :
    (read b u a).legal b ∧ Follows b h (read b u a) (read b u t) := by
  simp only [step,Bool.and_eq_true,decide_eq_true_eq] at ok
  rw [Follows, turn hb le ok.1.1]
  refine ⟨?_,ok.2⟩
  have good := ok.1.2
  rw [← turn hb le ok.1.1] at good
  exact good

theorem chain_correct (hb : 1 < b) (le : b ≤ 2^u) (ok : test b u h first a xs = true) :
    chain b h (read b u first) (read b u a) (xs.map (read b u)) = true := by
  induction xs generalizing a with
  | nil =>
    simp only [chain, List.map_nil, Bool.and_eq_true, decide_eq_true_eq]
    exact accepted hb le ok
  | cons t ts ih =>
    simp only [test, Bool.and_eq_true] at ok
    simp only [List.map_cons, chain, Bool.and_eq_true, decide_eq_true_eq]
    exact ⟨accepted hb le ok.1, ih ok.2⟩

theorem checked (hb : 1 < b) (le : b ≤ 2^u)
    (ok : test b u h first first xs = true) (k : Nat) :
    Lychrel hb ((read b u first).num b k) :=
  RunCertificate.checked hb (chain_correct hb le ok) k

#print axioms PackedRuns.checked

end PackedRuns
