import MomentRows

/-! The larger family of all suitable numbers also has a small fraction of nonroots. -/
namespace DecimalMoment
open Coded ImagePairs DecimalAncestor DecimalObstruction DecimalMiddle DecimalShare
set_option maxHeartbeats 4500000
set_option maxRecDepth 8192
variable {u v w : W} {q n k i j b x y z : Nat} {s t : Cut} {a : D}
variable {qs : List Nat} {ws : List W}

open PellMiddle (tally)
open Nine (reaches gap)
open PellLengths (avoids match196)
open Ordinary (orbit rev)
variable {P : W → Prop} {g L r : Nat}

def majority (L : Nat) (P : W → Prop) :=
  10^rarity L*tally L (hit P)≤tally L P ∧ factor L*10^power L ≤ 10*tally L (root P)

theorem finite (h : stable P) (pos : ∀ w, P w → 0<lead w) (l : 45≤L)
    (count : abundant L P) : majority L P := by
  have lim : 9≤factor L := by unfold factor;split <;> decide
  have base := Nat.le_trans (Nat.mul_le_mul_right (10^power L) lim) count
  have small := rare h pos (show 2≤L by omega)
    (Nat.le_of_mul_le_mul_left base (by decide : 0<9)) (.inr (budget l).2)
  have f : 10≤10^rarity L := Nat.pow_le_pow_right (n:=10) (by decide) (budget l).1
  have k := Nat.le_trans (Nat.mul_le_mul_right (tally L (hit P)) f) small
  have t := decomposition P L
  exact ⟨small,Nat.le_trans count (by omega)⟩

theorem enlarge (h : abundant L (reaches (gap L))) (inc : ∀ w, reaches (gap L) w → P w) :
    abundant L P :=
  Nat.le_trans h (Nat.mul_le_mul_left 9 (PellLengths.mono (fun w _ => inc w)))

theorem shift (p : 0<lead w) (m : 0<lead u) (e : mirrorSum u=mirrorSum w) :
    PellFront.T (value u)=PellFront.T (value w) :=
  (equal_sum m).symm.trans (e.trans (equal_sum p))

theorem stable_nine (g : Nat) : stable (reaches g) := by
  intro w p u l _ m a
  have o := shift p.1 l m
  refine ⟨l,?_,?_⟩
  · rw [Nine.early,o]
    exact ⟨a,p.2.1.2⟩
  rw [show 9=8+1 by decide,Nine.shift,o,←Nine.shift]
  exact p.2.2

theorem stable_avoid (r : Nat) : stable (avoids r) := by
  intro w p u l _ m a
  refine ⟨l,?_⟩
  intro i j
  cases i with
  | zero => exact a
  | succ i =>
    rw [Nine.shift,shift p.1 l m,←Nine.shift]
    exact p.2 _ j

theorem stable_match (r : Nat) : stable (match196 r) := by
  intro w p u l _ m a
  refine ⟨l,?_⟩
  intro i j
  cases i with
  | zero => exact iff_of_false a (by decide +kernel : 196≠rev 10 196)
  | succ i =>
    rw [Nine.shift,shift p.1 l m,←Nine.shift]
    exact p.2 _ j

#print axioms finite
#print axioms stable_nine
#print axioms stable_avoid
#print axioms stable_match
end DecimalMoment
