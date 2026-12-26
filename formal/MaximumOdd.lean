import CoefficientOdd

/-!
Odd bases admit no exact passage from D copies of the largest
digit to 2D copies, except the universal D=1 passage.
-/
namespace Maximum
open Middle (width)
open Coded
open Ordinary (rev)
variable {b : Nat} (hb : 1 < b)
include hb

theorem two_steps : term b 1 2 = seed b 2 := by
  have m : width hb 1 ≤ 1 := Middle.length_limit hb (by rw [Nat.pow_one]; omega)
  have f : 0 < width hb 1 := by
    by_cases z : width hb 1 = 0
    · have := Middle.within hb 1
      rw [z,Nat.pow_zero] at this
      omega
    omega
  have eq : 1 = rev b 1 := by
    rw [Ordinary.palindrome hb]
    have e : (digits hb 1).length = 1 := by change width hb 1 = 1; omega
    obtain ⟨d,p⟩ := List.length_eq_one_iff.mp e
    rw [p]; rfl
  apply (crossing hb (D:=1) (t:=1) (by decide)).mpr
  rw [(first_two hb).1]
  exact ⟨by omega,eq⟩

theorem no_odd {D t : Nat} (odd : b%2 = 1) (d : 2 ≤ D) :
    term b D t ≠ seed b (2*D) := by
  cases t with
  | zero =>
    have s := (seed_length hb (D:=D) (by omega)).1
    have a := (seed_length hb (D:=2*D) (by omega)).1
    change seed b D ≠ _
    intro e
    rw [e] at s; omega
  | succ t =>
    intro e
    obtain ⟨w,pal⟩ := (crossing hb (D:=D) (by omega)).mp e
    cases t with
    | zero =>
      have len : width hb (coefficient hb 0) = 0 := by simp [coefficient,width,digits]
      omega
    | succ j =>
      by_cases z : j = 0
      · rw [z,Nat.zero_add,(first_two hb).1] at w
        have m : width hb 1 ≤ 1 := Middle.length_limit hb (by rw [Nat.pow_one]; omega)
        omega
      exact Aux.after_one hb odd (by omega : 0 < j) pal

theorem odd_iff {D : Nat} (odd : b%2 = 1) (d : 0 < D) :
    (∃ t, term b D t = seed b (2*D)) ↔ D = 1 := by
  constructor
  · rintro ⟨t,h⟩
    by_cases e : D = 1
    · exact e
    exact False.elim (no_odd hb odd (by omega) h)
  · rintro rfl
    exact ⟨2,two_steps hb⟩

theorem odd_length {D t : Nat} (odd : b%2 = 1) (base : 5 ≤ b) (d : 2 ≤ D)
    (time : 0 < t) (pal : term b D t = rev b (term b D t)) :
    2*D < width hb (term b D t) :=
  longer hb (by omega) (by omega) time pal (no_odd hb odd d)

#print axioms Maximum.odd_iff
#print axioms Maximum.odd_length
end Maximum
