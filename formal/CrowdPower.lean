import CrowdMatch

/-! One-scale induction. All constants and exponent comparisons are
natural numbers. The scale for k is at most 3/10 after shifting by four. -/
namespace DecimalLifespan
open DecimalCrowds
open DecimalRoots hiding span
open DecimalTypical (Frame)
open DecimalRenewal
set_option maxHeartbeats 3000000
variable {x n t l r i j k a b h s d u K m : Nat} {v : Nat → Frame → Nat}

theorem base_case (low : 5≤j) (high : j≤8) :
    (12+5*j)^25 ≤ 37^25*(j-4)^14 := by
  have a : j=5 ∨ j=6 ∨ j=7 ∨ j=8 := by omega
  rcases a with rfl|rfl|rfl|rfl|rfl <;> decide

theorem small_Y (steps : t≤5*gains x t)
    (few : ∀ s, s≤t → tally n (hole (O x s) 0) ≤ K)
    (low : 5≤j) (high : j≤8) :
    (Y x n t K j)^25 ≤ (37*(gains x t*K))^25*(j-4)^14 := by
  have a : F x n t j≤j*(5*(gains x t*K)) := by
    have b := Nat.mul_le_mul_right K steps
    rw [Nat.mul_assoc] at b
    rw [F,←acc_const]
    apply acc_le
    intro i _
    exact Nat.le_trans (raw i K (fun s hs => few s (by omega))).1 b
  have b : Y x n t K j ≤ (12+5*j)*(gains x t*K) := by
    rw [Y,Nat.add_mul,Nat.mul_assoc,Nat.mul_left_comm j 5] at *
    omega
  calc
    _ ≤ ((12+5*j)*(gains x t*K))^25 := Nat.pow_le_pow_left b 25
    _ = (12+5*j)^25*(gains x t*K)^25 := Nat.mul_pow _ _ _
    _ ≤ (37^25*(j-4)^14)*(gains x t*K)^25 := Nat.mul_le_mul_right _ (base_case low high)
    _ = _ := by rw [Nat.mul_pow 37]; ac_rfl


theorem shrink (x z : Nat) (le : 51*x≤100*z) :
    51^25*x^25 ≤ 100^25*z^25 := by
  rw [←Nat.mul_pow,←Nat.mul_pow]
  exact Nat.pow_le_pow_left le _

theorem comparison (k : Nat) :
    100^25*(knee k-4)^14 ≤ 51^25*(k-4)^14 := by
  have q : 10*(knee k-4)≤3*(k-4) := by unfold knee; omega
  apply Nat.le_of_mul_le_mul_left _ (by decide : 0<10^14)
  calc
    10^14*(100^25*(knee k-4)^14) = 100^25*(10*(knee k-4))^14 := by rw [Nat.mul_pow]; ac_rfl
    _ ≤ 100^25*(3*(k-4))^14 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left q _)
    _ = (100^25*3^14)*(k-4)^14 := by rw [Nat.mul_pow,Nat.mul_assoc]
    _ ≤ 10^14*51^25*(k-4)^14 := Nat.mul_le_mul_right _ (by decide)
    _ = _ := Nat.mul_assoc _ _ _

theorem bound (cert : Gauge v) (p : 0<x) (space : 2*n+2≤W x)
    (g : 2*n≤gains x t) (steps : t≤5*gains x t) (small : K<n)
    (low : 5≤m) (hi : 10+m≤K) (few : ∀ s, s≤t → tally n (hole (O x s) 0) ≤ K) :
    (Y x n t K m)^25 ≤ (37*(gains x t*K))^25*(m-4)^14 := by
  induction m using Nat.strongRecOn with
  | ind m ih =>
    by_cases b : m≤8
    · exact small_Y steps few low b
    have a := ih (knee m) (by unfold knee; omega) (by unfold knee; omega) (by unfold knee; omega)
    have e := recurrence cert p space low (by omega) (by omega) g few
    apply Nat.le_of_mul_le_mul_left _ (by decide : 0<51^25)
    calc
      _ ≤ 100^25*(Y x n t K (knee m))^25 := shrink _ _ e
      _ ≤ 100^25*((37*(gains x t*K))^25*(knee m-4)^14) := Nat.mul_le_mul_left _ a
      _ = (37*(gains x t*K))^25*(100^25*(knee m-4)^14) := by ac_rfl
      _ ≤ (37*(gains x t*K))^25*(51^25*(m-4)^14) := Nat.mul_le_mul_left _ (comparison m)
      _ = _ := by ac_rfl

#print axioms bound
end DecimalLifespan
