import MomentAggregate
import PellCount

/-! Uniform cubic bound for any union of image classes, allowing the deletion of the initial palindromes. -/
namespace DecimalMoment
open Coded ImagePairs DecimalAncestor DecimalObstruction DecimalMiddle DecimalShare
set_option maxHeartbeats 4500000
set_option maxRecDepth 8192
variable {u v w : W} {q n k i j b x y z : Nat} {s t : Cut} {a : D}
variable {qs : List Nat} {ws : List W}

open PellMiddle (tally)
variable {P : W → Prop} {r L S E M A B : Nat}

theorem decomposition (P : W → Prop) (L : Nat) :
    tally L P=tally L (root P)+tally L (hit P) := by
  have k := PellCount.split L (root P) (hit P) (fun _ _ l r => l.2 r.2)
  rw [←k]
  apply PellCount.congr
  intro w _
  simp only [root,hit]
  grind

def depth (L : Nat) := L/2-1

theorem density (h : stable P) (pos : ∀ w, P w → 0<lead w) (l : 2≤L) :
    4^depth L * tally L (hit P)^3 ≤ 11^depth L * 307040 * tally L P^2 := by
  let n := depth L
  have a : 2*n+2+L%2=L := by unfold n depth;omega
  have d := scale_all h pos n (show L%2≤1 by omega)
  rw [a] at d
  have sm : tally L (hit P)≤tally L P := by have := decomposition P L;omega
  have steps := Nat.mul_le_mul_left (4^n) (recover d sm)
  have eq : 4^n*charge^n=11^n*unitCost^n := by
    rw [← Nat.mul_pow,← Nat.mul_pow,show 4*charge=11*unitCost by decide]
  apply Nat.le_of_mul_le_mul_left _ (Nat.pow_pos (show 0<unitCost by decide) (n:=n))
  refine Nat.le_trans (Nat.le_of_eq ?_) (Nat.le_trans steps (Nat.le_of_eq ?_))
  · unfold n;ac_rfl
  · calc
      _ = (4^n*charge^n)*307040*tally L P^2 := by ac_rfl
      _ = _ := by rw [eq];unfold n;ac_rfl

theorem monotone_pow (h : A^k≤B^k) (p : 0<k) : A≤B := by
  rcases Nat.lt_or_ge B A with f|f
  · have := Nat.pow_lt_pow_left f (Nat.ne_of_gt p)
    omega
  exact f

theorem fraction (c : 4^n*E^3≤11^n*307040*S^2)
    (h : M^3*307040*11^n ≤ 4^n*S) : M*E≤S := by
  have a := Nat.le_trans (Nat.mul_le_mul_left (M^3) c)
    (show M^3*(11^n*307040*S^2)≤(4^n*S)*S^2 by
      refine Nat.le_trans (Nat.le_of_eq ?_) (Nat.mul_le_mul_right _ h);ac_rfl)
  apply monotone_pow (k:=3) _ (by decide)
  apply Nat.le_of_mul_le_mul_left _ (Nat.pow_pos (show 0<4 by decide) (n:=n))
  rw [Nat.mul_pow]
  exact Nat.le_trans (Nat.le_of_eq (by ac_rfl)) (Nat.le_trans a (Nat.le_of_eq (by grind)))

#print axioms density
#print axioms fraction
end DecimalMoment
