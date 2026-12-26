import SevenExtreme
import SevenAlternation

/-!
Actual positive integers, with no length or carry data supplied by
the user. Agreement of the two outside words suffices to link steps.
-/
namespace Seven
open Coded

abbrev Septenary := Word 7
theorem base : 1 < 7 := by decide
abbrev next := Middle.next 7
abbrev digits7 := digits base
abbrev atPos := @Middle.atPos 7
abbrev width := Middle.width base
abbrev low := Middle.low base
abbrev high := Middle.high base
abbrev lower := Middle.lower base
abbrev upper := Middle.upper base

abbrev small := Middle.small base
abbrev bit_bound := Middle.bit_bound base
abbrev column := Middle.column base
abbrev high_column := Middle.high_column base
theorem positive {n : Nat} (h : 0 < width n) : 0 < n := Middle.positive base h
theorem leading {n : Nat} (h : 0 < n) : 0 < high n 0 := Middle.leading base h
theorem within (n : Nat) : n < 7^width n := Middle.within base n
theorem grows (n : Nat) (p : 0 < n) :
    width (next n) = width n + upper n 0 ∧ (upper n 0 = 1 → high (next n) 0 = 1) :=
  Middle.grows base n p
theorem length_step (n : Nat) :
    width n ≤ width (next n) ∧ width (next n) ≤ width n+1 :=
  Middle.length_step base n

/-- The two pairs may overlap. There are no tests on other digits. -/
def Aligned (W n : Nat) : Prop :=
  W+2 ≤ width n ∧ ∀ j, W ≤ j → j ≤ W+1 →
    low n j = low n W ∧ high n j = low n W

def Agree (W n m : Nat) : Prop :=
  ∀ j, j ≤ W+1 → low n j = low m j ∧ high n j = high m j

structure Window (W N : Nat) (n : Nat → Nat) : Prop where
  aligned : ∀ t, t ≤ N → Aligned W (n t)
  step : ∀ t, t < N → Agree W (next (n t)) (n (t+1))

variable {W N : Nat} {n : Nat → Nat}

def frame (z : Window W N n) : Frame where
  W := W
  N := N
  x := fun t => low (n t)
  y := fun t => high (n t)
  c := fun t => lower (n t)
  h := fun t => upper (n t)
  d := fun t => low (n t) W
  digits := fun _ _ _ _ => ⟨small _ _,small _ _⟩
  bits := fun _ _ => ⟨bit_bound _ _,bit_bound _ _⟩
  first := fun t ht => ⟨rfl,leading (positive (by have := (z.aligned t ht).1; omega))⟩
  low := by
    intro t ht j hj
    rw [←(z.step t ht j hj).1]
    exact column _ _
  high := by
    intro t ht j hj
    have : upper (n t) 0 ≤ 1 := bit_bound _ _
    rw [←(z.step t ht (j+upper (n t) 0) (by omega)).2]
    exact high_column _ _ (by change j < width (n t); have := (z.aligned t (by omega)).1; omega)
  inserted := by
    intro t ht e
    have h := (z.aligned t (by omega)).1
    rw [←(z.step t ht 0 (by omega)).2]
    exact (grows (n t) (positive (by omega))).2 e
  middle := fun t ht => (z.aligned t ht).2

theorem window_bound (z : Window W N n) : N ≤ 11*W+2 :=
  (frame z).duration (frame z).alternating_bound

theorem orbit_bound (m W N : Nat)
    (z : ∀ t, t ≤ N → Aligned W (Ordinary.orbit 7 m t)) : N ≤ 11*W+2 := by
  refine window_bound (n:=Ordinary.orbit 7 m) ⟨z,?_⟩
  intro t _ j _
  rw [Ordinary.orbit]
  exact ⟨rfl,rfl⟩

theorem escapes (m W : Nat) :
    ∃ t, t ≤ 11*W+3 ∧ ¬ Aligned W (Ordinary.orbit 7 m t) := by
  apply Classical.byContradiction
  intro all
  have := orbit_bound m W (11*W+3) (fun t ht =>
    Classical.byContradiction (fun k => all ⟨t,ht,k⟩))
  omega

#print axioms Seven.window_bound
#print axioms Seven.orbit_bound
#print axioms Seven.escapes
end Seven
