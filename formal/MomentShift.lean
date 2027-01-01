import MomentTensor

/-! Compress the forty shifted states to a residue and one carry bit. -/
namespace DecimalMoment
open Coded ImagePairs DecimalAncestor DecimalObstruction DecimalMiddle DecimalShare
set_option maxHeartbeats 4500000
set_option maxRecDepth 8192
variable {u v w : W} {q n k i j b x y z : Nat} {s t : Cut} {a : D}
variable {qs : List Nat} {ws : List W}

set_option maxHeartbeats 180000000

def index (i : Node) := 2*residue i+high i

theorem smallIndex (i : Node) : index i<22 := by
  have a : residue i<11 := Nat.mod_lt _ (by decide)
  have b : high i≤1 := i.2.bits.1
  unfold index
  omega

def attempt (H h x q t : Nat) : List Nat :=
  if h≤10*H+x ∧ 10*H+x≤18+h ∧ x≤q ∧ q<x+10 then [2*t+h] else []

def slide : Move := fun j q =>
  let H := j%2
  let R := j/2
  let z := (R+1-H)%11
  let x := (z+9)%10
  let t := (q+11-R)%11
  let a := attempt H 0 x q t
  let b := attempt H 1 ((x+1)%10) q t
  if x=9 then b++a else a++b

def agrees (d : D) (s : Cut) :=
  alphabet.all fun q => (choices (d,s) q).map index==slide (index (d,s)) q

theorem slide_eq (h : q≤18) (i : Node) :
    (choices i q).map index=slide (index i) q := by
  have a : (List.finRange 10).all (fun d =>
      [Cut.a,.b,.c,.d].all (agrees d))=true := by decide +kernel
  obtain ⟨d,s⟩ := i
  have b := List.all_eq_true.mp a d (List.mem_finRange d)
  have c : s∈[Cut.a,.b,.c,.d] := by cases s <;> simp
  exact beq_iff_eq.mp (List.all_eq_true.mp (List.all_eq_true.mp b s c)
    q (List.mem_range.mpr (by omega)))

#print axioms slide_eq
end DecimalMoment
