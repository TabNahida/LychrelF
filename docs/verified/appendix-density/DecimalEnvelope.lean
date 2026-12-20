import DecimalWeights
import CheckEight
import CheckThree

/-! Sharp inequalities for the cumulative number of visits to
palindromes, including multiple visits after the first. -/
namespace FourPhase.Prefix.Numeric
open Orbit Ordinary

set_option maxHeartbeats 36000000
set_option maxRecDepth 30000

theorem leading_hits : hits 10000 4 = 4 ∧ hits 10000 12 = 9 ∧ hits 10000 18 = 11 := by
  simp [hits,hit,orbit,rev,revAcc]

theorem simple (n t : Nat) : hits n t ≤ t := by
  induction t with
  | zero => exact Nat.le_refl _
  | succ t ih =>
    rw [hits]
    unfold hit
    split <;> omega

theorem quick {n : Nat} (pos : 0 < n) (t : Nat) :
    8*hits n t ≤ 5*t+12 ∧ 3*hits n t ≤ t+15 := by
  have x := frequency CardsEight.checked pos t
  have y := frequency CardsThree.checked pos t
  omega

/-- Linear interpolation, stated over natural numbers so every
nonnegative rational weight up to 6 is covered. -/
theorem envelope {H t a b c : Nat} (u : H ≤ t)
    (v : 8*H ≤ 5*t+12) (w : 3*H ≤ t+15) (z : 6*H ≤ t+48)
    (lim : b ≤ 6*a) (h₄ : 4*b ≤ 4*a+c) (h₁₂ : 9*b ≤ 12*a+c)
    (h₁₈ : 11*b ≤ 18*a+c) : b*H ≤ a*t+c := by
  by_cases m : b ≤ a
  · exact Nat.le_trans (Nat.mul_le_mul m u) (Nat.le_add_right _ _)
  by_cases r : 5*b ≤ 8*a
  · obtain ⟨x,hx⟩ := Nat.exists_eq_add_of_le r
    obtain ⟨y,hy⟩ := Nat.exists_eq_add_of_le (show a ≤ b by omega)
    have f := Nat.mul_le_mul_left x u
    have g := Nat.mul_le_mul_left y v
    have eh : x*H+y*(8*H) = 3*(b*H) := by
      rw [←Nat.mul_assoc y,←Nat.add_mul,←Nat.mul_assoc,show x+y*8=3*b by omega]
    have et : x*t+y*(5*t+12) = 3*(a*t)+12*y := by
      rw [Nat.mul_add,←Nat.mul_assoc y,←Nat.add_assoc,←Nat.add_mul,←Nat.mul_assoc 3,
        show x+y*5=3*a by omega,Nat.mul_comm y 12]
    omega
  by_cases l : b ≤ 3*a
  · obtain ⟨x,hx⟩ := Nat.exists_eq_add_of_le l
    obtain ⟨y,hy⟩ := Nat.exists_eq_add_of_le (show 8*a ≤ 5*b by omega)
    have f := Nat.mul_le_mul_left x v
    have g := Nat.mul_le_mul_left y w
    have eh : x*(8*H)+y*(3*H) = 7*(b*H) := by
      rw [←Nat.mul_assoc x,←Nat.mul_assoc y,←Nat.add_mul,←Nat.mul_assoc,show x*8+y*3=7*b by omega]
    have et : x*(5*t+12)+y*(t+15) = 7*(a*t)+(12*x+15*y) := by
      rw [Nat.mul_add,Nat.mul_add y,←Nat.mul_assoc x,Nat.add_add_add_comm,←Nat.add_mul,
        ←Nat.mul_assoc 7,show x*5+y=7*a by omega,Nat.mul_comm y 15,Nat.mul_comm x 12]
    omega
  · obtain ⟨x,hx⟩ := Nat.exists_eq_add_of_le lim
    obtain ⟨y,hy⟩ := Nat.exists_eq_add_of_le (show 3*a ≤ b by omega)
    have f := Nat.mul_le_mul_left x w
    have g := Nat.mul_le_mul_left y z
    have eh : x*(3*H)+y*(6*H) = 3*(b*H) := by
      rw [←Nat.mul_assoc x,←Nat.mul_assoc y,←Nat.add_mul,←Nat.mul_assoc,show x*3+y*6=3*b by omega]
    have et : x*(t+15)+y*(t+48) = 3*(a*t)+(15*x+48*y) := by
      rw [Nat.mul_add,Nat.mul_add y,Nat.add_add_add_comm,←Nat.add_mul,←Nat.mul_assoc 3,
        show x+y=3*a by omega,Nat.mul_comm y 48,Nat.mul_comm x 15]
    omega

#print axioms FourPhase.Prefix.Numeric.leading_hits
#print axioms FourPhase.Prefix.Numeric.quick
#print axioms FourPhase.Prefix.Numeric.envelope
end FourPhase.Prefix.Numeric
