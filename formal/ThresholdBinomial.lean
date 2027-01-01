import ThresholdLower

/-! An elementary binomial lower estimate with constants independent of the width. -/
namespace DecimalThreshold
open DecimalMoment
open PellMiddle (tally)
open Coded ImagePairs DecimalAncestor DecimalObstruction DecimalMiddle DecimalShare
set_option maxHeartbeats 4500000
set_option maxRecDepth 8192
variable {u v w : W} {q n k i j b x y z : Nat} {s t : Cut} {a : D}
variable {qs : List Nat} {ws : List W}

variable {P : W → Prop} {r L m d B S E : Nat}

theorem mark (n k : Nat) :
    (k+1)*pick n (k+1)+k*pick n k=n*pick n k := by
  have zero (i : Nat) : pick i 0=1 := by cases i <;> rfl
  induction n generalizing k with
  | zero => cases k <;> simp [pick]
  | succ n ih =>
    cases k with
    | zero =>
      have a : pick n 1=n := by simpa [zero] using ih 0
      simp [pick,a,zero]
    | succ k =>
      have a := ih k
      have b := ih (k+1)
      simp only [pick]
      simp only [Nat.add_mul,Nat.mul_add,Nat.one_mul] at a b ⊢
      omega

def factor : Nat → Nat
  | 0 => 1
  | k+1 => 2*(k+1)*factor k

theorem positive (k : Nat) : 0<factor k := by
  induction k with
  | zero => exact Nat.le_refl 1
  | succ k ih =>
    rw [factor]
    exact Nat.mul_pos (by omega) ih

theorem lower_choose (l : 2*(k+2)≤n) : n^k≤factor k * pick (n-2) k := by
  induction k with
  | zero =>
    have c : pick (n-2) 0=1 := by cases n-2 <;> rfl
    simp [c,factor]
  | succ k ih =>
    have p := mark (n-2) k
    have t : n*pick (n-2) k ≤ 2*((k+1)*pick (n-2) (k+1)) := by
      have a := Nat.mul_le_mul_right (pick (n-2) k) (show n+2*k≤2*(n-2) by omega)
      rw [Nat.add_mul,Nat.mul_assoc,Nat.mul_assoc] at a
      omega
    rw [Nat.pow_succ,factor]
    refine Nat.le_trans (Nat.mul_le_mul_right _ (ih (by omega))) ?_
    rw [Nat.mul_assoc,Nat.mul_comm _ n]
    refine Nat.le_trans (Nat.mul_le_mul_left _ t) (Nat.le_of_eq ?_)
    ac_rfl

theorem dominates (c k n : Nat) (l : 2*(k+3)≤n) (big : c*2^(k+3)*factor (k+1)≤n) :
    c*2^n*n^k ≤ pick (n-2) (k+1)*2^(n-2-(k+1)) := by
  have p := lower_choose (n:=n) (k:=k+1) (by omega)
  have a : c*2^(k+3)*n^k ≤ pick (n-2) (k+1) := by
    apply Nat.le_of_mul_le_mul_left _ (positive (k+1))
    refine Nat.le_trans ?_ p
    rw [Nat.pow_succ n,Nat.mul_comm (n^k),←Nat.mul_assoc,Nat.mul_comm (factor (k+1))]
    exact Nat.mul_le_mul_right _ big
  refine Nat.le_trans (Nat.le_of_eq ?_) (Nat.mul_le_mul_right _ a)
  calc
    _ = c*(2^(k+3)*2^(n-2-(k+1)))*n^k := by
      rw [←Nat.pow_add,show k+3+(n-2-(k+1))=n by omega]
    _ = _ := by ac_rfl

#print axioms dominates
end DecimalThreshold
