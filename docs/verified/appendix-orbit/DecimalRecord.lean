import DecimalAttain
import DecimalRings

/-! A finite time at which the extremal growth of a particular infinite
    decimal orbit is attained. No assumption about future hits is made. -/
namespace FourPhase.Orbit
open Ordinary
set_option maxRecDepth 18000
set_option maxHeartbeats 24000000

theorem ten :
    orbit 10 196 10 = 18211171 ∧ hits 196 10 = 0 ∧ size (orbit 10 196 10) = 8 ∧
      F (orbit 10 196 10) = 0 := by
  simp [hits,hit,orbit,rev,revAcc,F,feeAt,size,dec,Coded.digits]
  decide +kernel

theorem early_196 (t : Nat) (h : t < 10) :
    hits 196 t = 0 ∧ (2*gain 196 t > t ↔ t=9) ∧
    (t=9 → gain 196 t = 5 ∧ misses 196 t = 9) := by
  have k : t=0 ∨ t=1 ∨ t=2 ∨ t=3 ∨ t=4 ∨ t=5 ∨ t=6 ∨ t=7 ∨ t=8 ∨ t=9 := by omega
  rcases k with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
    simp [gain,misses,hits,hit,cost,next,orbit,rev,revAcc,Ordinary.width,view] <;> decide +kernel

theorem beyond_ten (t : Nat) (h : 10 ≤ t) :
    hits 196 t + 4*size (orbit 10 196 t) + F (orbit 10 196 t) ≤ 2*t+12 := by
  induction t with
  | zero => omega
  | succ t ih =>
    by_cases e : t+1 = 10
    · rw [e]
      have := ten
      omega
    have := ih (by omega)
    have c := two_charges (positive (n:=196) (by decide) t)
    unfold δ at c
    rw [hits,show orbit 10 196 (t+1) = next (orbit 10 196 t) by rfl]
    omega

theorem wide (t : Nat) : 3 ≤ size (orbit 10 196 t) :=
  Nat.le_trans (show 3 ≤ size 100 by rw [←width]; simp [Ordinary.width]) (monotone (big (by decide) _))

/-- The ninth step is the only time the digit gain exceeds half
    the elapsed time. Even adding the palindrome count to four times
    the gain leads to precisely the same exceptional index. -/
theorem only_nine (t : Nat) :
    (2*gain 196 t > t ↔ t = 9) ∧ (hits 196 t + 4*gain 196 t > 2*t ↔ t = 9) := by
  by_cases h : t < 10
  · have := early_196 t h
    omega
  · have k := beyond_ten t (by omega)
    have := start.1
    have := wide t
    unfold gain
    rw [width,width]
    omega

theorem sharp_196 (t : Nat) :
    misses 196 t + 70*gain 196 t ≤ 35*t + 44 ∧
    hits 196 t + 4*gain 196 t ≤ 2*t + 2 ∧
    misses 196 9 + 70*gain 196 9 = 35*9 + 44 ∧
    hits 196 9 + 4*gain 196 9 = 2*9 + 2 := by
  have a := only_nine t
  have b := decimal_196 t
  have h := early_196 9 (by decide)
  have w : Ordinary.width 10 196 = 3 := (width 196).trans start.1
  by_cases d : t = 9
  · subst t; omega
  · have wa : 3 ≤ Ordinary.width 10 (orbit 10 196 t) := by rw [width]; exact wide t
    unfold gain at *
    omega

#print axioms FourPhase.Orbit.ten
#print axioms FourPhase.Orbit.early_196
#print axioms FourPhase.Orbit.beyond_ten
#print axioms FourPhase.Orbit.only_nine
#print axioms FourPhase.Orbit.sharp_196
end FourPhase.Orbit
