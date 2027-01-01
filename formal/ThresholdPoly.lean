import ThresholdUpper

/-! Choose the auxiliary weight proportional to the width for a polynomial exceptional term. -/
namespace DecimalThreshold
open DecimalMoment
open PellMiddle (tally)
open Coded ImagePairs DecimalAncestor DecimalObstruction DecimalMiddle DecimalShare
set_option maxHeartbeats 4500000
set_option maxRecDepth 8192
variable {u v w : W} {q n k i j b x y z : Nat} {s t : Cut} {a : D}
variable {qs : List Nat} {ws : List W}

variable {P : W → Prop} {r L m d B S E : Nat}

theorem bernoulli (j n : Nat) (h : j≤n) :
    n*(2*n+1)^j≤(n+j)*(2*n)^j := by
  induction j with
  | zero => simp
  | succ j ih =>
    have small : (n+j)*(2*n+1)≤(n+(j+1))*(2*n) := by
      rw [Nat.mul_add,Nat.mul_one,←Nat.add_assoc n,Nat.succ_mul (n+j)];omega
    rw [Nat.pow_succ,Nat.pow_succ (2*n),←Nat.mul_assoc,←Nat.mul_assoc]
    refine Nat.le_trans (Nat.mul_le_mul_right _ (ih (by omega))) ?_
    rw [Nat.mul_right_comm,Nat.mul_right_comm (n+(j+1))]
    exact Nat.mul_le_mul_right _ small

theorem growing (n : Nat) (l : 0<n) :
    (2*(98*n)+98)^n ≤ (98*n)^n*(2*2^n) := by
  have r : (2*n+1)^n≤2*(2*n)^n := by
    apply Nat.le_of_mul_le_mul_left _ l
    rw [←Nat.mul_assoc,show n*2=n+n by omega]
    exact bernoulli _ _ (Nat.le_refl _)
  rw [show 2*(98*n)+98=98*(2*n+1) by omega,Nat.mul_pow,Nat.mul_pow 98 n]
  refine Nat.le_trans (Nat.mul_le_mul_left _ r) (Nat.le_of_eq ?_)
  rw [Nat.mul_pow 2 n];ac_rfl

theorem polynomial (h : stable P) (pos : ∀ w, P w → 0<lead w) (l : 0<n)
    (k : Nat) (small : r≤1) :
    6^k*tally (2*n+2+r) (hit P)≤4*5^k*tally (2*n+2+r) P+6^k*(1800*2^n*(98*n)^k) := by
  have p : 0<98*n := by omega
  have z := upper h pos p n k small
  unfold allowance at z
  apply Nat.le_of_mul_le_mul_left _ (Nat.pow_pos p (n:=n))
  rw [Nat.mul_add]
  refine Nat.le_trans z (Nat.add_le_add (Nat.le_refl _) ?_)
  have b := Nat.mul_le_mul_left 900 (growing n l)
  refine Nat.le_trans (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ b)) (Nat.le_of_eq ?_)
  rw [show 1800=900*2 by decide]
  ac_rfl

#print axioms polynomial
end DecimalThreshold
