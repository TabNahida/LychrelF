import LanguageMass
import SyntheticBounds

namespace DecimalLanguage
open Lean.Grind
open DecimalSynthetic (Gaussian gaussian_value LogLaw)
attribute [local instance 100] Semiring.natCast Ring.intCast
set_option maxHeartbeats 1600000
variable {R : Type} [Field R] [LE R] [LT R] [Std.IsLinearOrder R]
  [Std.LawfulOrderLT R] [OrderedRing R]
variable {L cut : Int → R} {h n b : Nat} {u v : Int} {p r : R}

/-- A lower bound for the infimum of the logarithmic counts per symbol.
Using lower bounds avoids a completeness assumption on the target field. -/
def Below (measure : Nat → R) (p : R) :=
  ∀ n : Nat, 0<n → (n:R)*p ≤ measure n

noncomputable def price (b : Nat) (cut L : Int → R) : Nat → R :=
  fun n => cut (count b n) * L 2

noncomputable def finite (b h : Nat) (L : Int → R) : Nat → R :=
  fun n => L (window b h n)

omit [LE R] [LT R] [Std.IsLinearOrder R] [Std.LawfulOrderLT R] [OrderedRing R] in
theorem aligned_count (g : Gaussian L cut) (q : 0<b) (n : Nat) :
    price b cut L n=L (count b n) := by
  have := positive q n
  exact gaussian_value g (by omega)

/-- No hypothesis about extension of compatible local words is needed. -/
theorem all_windows (g : Gaussian L cut) (l : LogLaw L) (q : 0<b) :
    Below (price b cut L) p ↔ ∀ h : Nat, 0<h → Below (finite b h L) p := by
  constructor
  · intro a h _ n e
    have r := a n e
    rw [aligned_count g q] at r
    have s := (sandwich b h n).1
    have z := positive q n
    unfold finite
    by_cases t : window b h n=count b n
    · rwa [t]
    have := l.mono (count b n) (window b h n) (by omega) (by omega)
    grind
  intro a n e
  have r := a n e n e
  rw [aligned_count g q]
  unfold finite at r
  rwa [(sandwich b n n).2 (Nat.le_refl n)] at r

open Classical
/-- List the logarithms of the nonzero eigenvalue moduli with multiplicity.
Zero roots produce no term, but still count towards the degree. -/
noncomputable def excess (c : R) : List R → R
  | [] => 0
  | a::xs => (if c<a then a-c else 0)+excess c xs

theorem nonnegative (c : R) (xs : List R) : 0≤excess c xs := by
  induction xs with
  | nil => simp [excess]
  | cons a xs ih => rw [excess]; split <;> grind

theorem radius (c : R) (xs : List R) :
    excess c xs=0 ↔ ∀ a, a∈xs → a≤c := by
  induction xs with
  | nil => simp [excess]
  | cons a xs ih =>
    have := nonnegative c xs
    rw [excess]
    have t : (∀ v, v∈a::xs → v≤c) ↔ (a≤c ∧ ∀ v, v∈xs → v≤c) := by simp
    rw [t,←ih]
    split <;> grind

end DecimalLanguage
