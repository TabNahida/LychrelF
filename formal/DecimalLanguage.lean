import LanguageCuts
import LanguagePeak

namespace DecimalLanguage
open Lean.Grind
open DecimalSynthetic (Gaussian gaussian_value LogLaw)
attribute [local instance 100] Semiring.natCast Ring.intCast
set_option maxHeartbeats 1600000
variable {R : Type} [Field R] [LE R] [LT R] [Std.IsLinearOrder R]
  [Std.LawfulOrderLT R] [OrderedRing R]
variable {L cut : Int → R} {h n b : Nat} {u v : Int} {p r : R}

abbrev Family := Nat → Int → Int → List Int
abbrev Measure (R : Type) := List Int → R

def NonzeroPoly (f : List Int) := ∃ z, z∈f ∧ z≠0

/-- External principal-quotient length formula for nonzero polynomials.
The list contains integer coefficients in ascending powers. -/
def MahlerLaw (len measure : Measure R) :=
  ∀ f, NonzeroPoly f → len f=measure f

/-- The data of det(u z I - v T_h). Logarithms of nonzero moduli are
listed with multiplicity. The analytic inputs are separate from SAC. -/
structure Spectrum (b : Nat) (L : Int → R) (measure : Measure R)
    (F : Family) (N : Nat → Nat) (roots : Nat → List R) (rate : Nat → R) : Prop where
  valid : ∀ h u v, 0<h → 0<u → 0<v → NonzeroPoly (F h u v)
  integral : ∀ h u v, 0<h → 0<u → 0<v →
    measure (F h u v)=(N h:R)*L u + excess (L u-L v) (roots h)
  largest : ∀ h, 0<h → rate h ∈ roots h ∧ ∀ a, a∈roots h → a≤rate h
  transfer : ∀ h, 0<h → ∀ a, Below (finite b h L) a ↔ a≤rate h

def DenseRatios (L : Int → R) :=
  ∀ a b : R, a<b → ∃ u v : Int, 0<u ∧ 0<v ∧ a<L u-L v ∧ L u-L v<b

variable {F : Family} {N : Nat → Nat} {roots : Nat → List R} {rate : Nat → R}
  {len measure : Measure R}

theorem threshold (s : MahlerLaw len measure) (t : Spectrum b L measure F N roots rate)
    (i : 0<h) (a : 0<u) (d : 0<v) :
    len (F h u v)=(N h:R)*L u ↔ rate h≤L u-L v := by
  rw [s _ (t.valid _ _ _ i a d),t.integral _ _ _ i a d]
  have e := radius (L u-L v) (roots h)
  obtain ⟨w,q⟩ := t.largest h i
  constructor
  · intro r
    exact e.mp (by grind) (rate h) w
  intro r
  rw [e.mpr (by intro x j;have := q x j;grind)]
  grind

/-- Every threshold applies to the same decimal language. The infimum
on the right can use all rational radii, with no spectral isolation. -/
theorem pressure (g : Gaussian L cut) (l : LogLaw L) (q : 0<b)
    (s : MahlerLaw len measure) (t : Spectrum b L measure F N roots rate)
    (d : DenseRatios L) :
    Below (price b cut L) p ↔
      ∀ (h : Nat) (u v : Int), 0<h → 0<u → 0<v →
        len (F h u v)=(N h:R)*L u → p≤L u-L v := by
  rw [all_windows g l q]
  constructor
  · intro e k u v i a c z
    have := (t.transfer k i p).mp (e k i)
    have := (threshold s t i a c).mp z
    grind
  intro e k i
  apply (t.transfer k i p).mpr
  apply Classical.byContradiction
  intro neg
  obtain ⟨u,v,a,c,m,r⟩ := d (rate k) p (by grind)
  have := e k u v i a c ((threshold s t i a c).mpr (by grind))
  grind

end DecimalLanguage
