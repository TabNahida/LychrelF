import MomentDensity

/-! Decimal exponents with a floor. The only rate comparison is the integer inequality 11^25 ≤ 4^25 * 10^11. -/
namespace DecimalMoment
open Coded ImagePairs DecimalAncestor DecimalObstruction DecimalMiddle DecimalShare
set_option maxHeartbeats 4500000
set_option maxRecDepth 8192
variable {u v w : W} {q n k i j b x y z : Nat} {s t : Cut} {a : D}
variable {qs : List Nat} {ws : List W}

open PellMiddle (tally)
variable {P : W → Prop} {r L S E M A B m : Nat}

theorem scale_cost (room : 25*(3*k+6)+11*n≤25*m) :
    (10^k)^3 * 307040 * 11^n ≤ 4^n * 10^m := by
  have lo : (10^k)^3*307040 ≤ 10^(3*k+6) := by
    rw [←Nat.pow_mul,Nat.mul_comm k 3,Nat.pow_add]
    exact Nat.mul_le_mul_left _ (by decide)
  refine Nat.le_trans (Nat.mul_le_mul_right _ lo) ?_
  apply monotone_pow (k:=25) _ (by decide)
  have rate := Nat.pow_le_pow_left (show 11^25≤4^25*10^11 by decide) n
  have z := Nat.pow_le_pow_right (n:=10) (by decide) room
  rw [Nat.pow_add,Nat.pow_mul,Nat.pow_mul,Nat.pow_mul] at z
  have t : (11^n)^25≤(4^n)^25*(10^11)^n := by
    rw [←Nat.pow_mul,Nat.mul_comm n 25,Nat.pow_mul,← Nat.pow_mul 4,Nat.mul_comm n 25,Nat.pow_mul]
    simpa only [Nat.mul_pow] using rate
  rw [Nat.mul_pow,Nat.mul_pow]
  refine Nat.le_trans (Nat.mul_le_mul_left _ t) ?_
  rw [Nat.mul_left_comm]
  apply Nat.mul_le_mul_left
  rw [←Nat.pow_mul,Nat.mul_comm _ 25,Nat.pow_mul,←Nat.pow_mul 10 m,Nat.mul_comm m 25,Nat.pow_mul]
  exact z

theorem rare (h : stable P) (pos : ∀ w, P w → 0<lead w) (l : 2≤L)
    (size : 10^m ≤ tally L P) (budget : k=0 ∨ 25*(3*k+6)+11*depth L≤25*m) :
    10^k*tally L (hit P)≤tally L P := by
  rcases budget with rfl|b
  · rw [Nat.pow_zero,Nat.one_mul];have := decomposition P L;omega
  exact fraction (density h pos l) (Nat.le_trans (scale_cost b) (Nat.mul_le_mul_left _ size))

#print axioms rare
end DecimalMoment
