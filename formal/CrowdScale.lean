import CrowdBirths
import CrowdBudget

/-! Weighted row identities and the second order estimate. -/
namespace DecimalCrowds
open DecimalRoots
open DecimalTypical (Frame)
variable {x n t l u : Nat} {v : Nat → Frame → Nat}

theorem sheet_row (x n t l) :
    sheet x n t l free + l*sheet x n t l tip ≤ sheet x n t l hole := by
  induction t with
  | zero => simp [sheet,sample]
  | succ t ih =>
    have a := Nat.mul_le_mul_left (E (O x t)) (row (O x t) l n)
    rw [Nat.mul_add,Nat.mul_left_comm _ l] at a
    unfold sheet at *
    rw [sample_next,sample_next,sample_next,Nat.mul_add l]
    omega

theorem sheet_split (x n t l) :
    sheet x n t (l+1) hole = sheet x n t l hole + sheet x n t l tip := by
  unfold sheet sample
  simp only [splitRow,Nat.mul_add,acc_add]

theorem total_fees (cert : Gauge v) (p : 0<x) (w : 2*n+2 ≤ W x)
    (size : 10 ≤ l) (small : l<n) (t : Nat) :
    span l * (2*totalAt x n t l Fresh+(l-10)*totalAt x n t l Initial) ≤
      2*(span l*n+sheet x n t l free) := by
  have a := acc_le (n:=t) fun s _ => fee (O x s) l n size
  rw [acc_mul,acc_add,acc_mul,acc_mul,acc_mul] at a
  exact Nat.le_trans a (Nat.mul_le_mul_left 2 (slots cert p w size small t))

-- B counts the starts of runs meeting the threshold, D those meeting
-- the next threshold. C counts new windows, J just the first ones.
theorem settle {B D C J I U H r : Nat} (pos : 0<u) (cover : 3*u ≤ 7*r)
    (stock : B ≤ n+C) (birth : B ≤ D+I+J) (init : u*I ≤ n)
    (cost : r*(2*C+u*J) ≤ 2*(r*n+U)) (sites : U+u*B ≤ H) :
    20*(u*B)+3*(u*(u*B)) ≤ 14*H+3*(u*(u*D))+15*(u*n) := by
  have a : r*(2*B+u*B) ≤ r*(u*D)+5*(r*n)+2*U := by
    have b := Nat.mul_le_mul_left u birth
    rw [Nat.mul_add,Nat.mul_add] at b
    have c : 2*B+u*B ≤ 2*C+u*J+u*D+3*n := by omega
    have d := Nat.mul_le_mul_left r c
    rw [Nat.mul_add _ (_+_) (3*n),Nat.mul_add _ (2*C+u*J) (u*D),Nat.mul_left_comm r 3] at d
    omega
  have b := Nat.mul_le_mul_left (3*u) a
  have c := Nat.mul_le_mul_right (2*U) cover
  have d := Nat.mul_le_mul_left (7*r) sites
  apply Nat.le_of_mul_le_mul_left (c:=r) _ (by omega)
  rw [Nat.mul_add _ _ (2*U),Nat.mul_add _ _ (5*_),Nat.mul_assoc 3,
      Nat.mul_assoc 3,Nat.mul_assoc 3,Nat.mul_left_comm u r,Nat.mul_left_comm u r,
      Nat.mul_left_comm u 5,Nat.mul_left_comm u r,Nat.mul_add u _ (u*B),Nat.mul_left_comm u 2] at b
  rw [Nat.mul_assoc 7,Nat.mul_left_comm r 2] at c
  rw [Nat.mul_add,Nat.mul_assoc 7,Nat.mul_assoc 7,Nat.mul_assoc 7] at d
  simp only [Nat.mul_add,Nat.mul_left_comm r 20,Nat.mul_left_comm r 3,
    Nat.mul_left_comm r 14,Nat.mul_left_comm r 15,Nat.mul_left_comm r 2] at b ⊢
  omega

theorem balance (cert : Gauge v) (p : 0<x) (w : 2*n+2 ≤ W x) (pos : 0<u)
    (small : u+10<n) (t : Nat) :
    let B := sheet x n t (u+10) tip
    let D := sheet x n t (u+11) tip
    let H := sheet x n t (u+10) hole
    20*(u*B)+3*(u*(u*B)) ≤ 14*H+3*(u*(u*D))+15*(u*n) := by
  have c := total_fees cert p w (by omega) small t
  rw [Nat.add_sub_cancel] at c
  have r := row x (u+10) n
  have a := limit n (hole x (u+10))
  have b := sheet_row x n t (u+10)
  rw [Nat.add_mul] at r b
  apply settle pos _ (inventory p (by omega) _ _) (starts_total p (by omega) (by omega) t) _ c
  · omega
  · unfold span; omega
  · omega

#print axioms balance
end DecimalCrowds
