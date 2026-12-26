import GuardFirst

/-!
A local way to exclude a palindromic successor, using the quiet
and growing cases of the one-step criterion. See also the earlier
PairRule proof in docs/verified/appendix-hit.
-/
namespace Marker
open Middle (width low high upper lower pair next)
open Ordinary (rev)
variable {b : Nat} (hb : 1 < b) {n j : Nat}

theorem tall (radix : 3 ≤ b) (pos : 0 < n) (rise : upper hb n 0 = 1)
    (pal : next b n = rev b (next b n)) (fit : j < width hb n) :
    pair hb n j = 0 ∨ pair hb n j = b+1 := by
  have all (i : Nat) (le : i < width hb n) :
      low hb (next b n) i = lower hb n i + upper hb n i ∧
      (pair hb n i = 0 ∨ pair hb n i = b+1) := by
    have lemma_step (a : Nat) (h : a < width hb n)
        (e : low hb (next b n) a = lower hb n a + upper hb n a) :
        low hb (next b n) (a+1) = lower hb n (a+1) + upper hb n (a+1) ∧
          (pair hb n a = 0 ∨ pair hb n a = b+1) := by
      have p := Middle.low_column hb n a
      have q := Middle.high_column hb n a h
      rw [rise,←(Guard.pal_iff hb _).mp pal (a+1) (by rw [(Middle.grows hb n pos).1]; omega)] at q
      have : low hb (next b n) (a+1) < b := Middle.small hb _ _
      have : upper hb n (a+1) ≤ 1 := Middle.bit_bound hb _ _
      rcases Middle.lo_bit hb n (a+1) with f|f <;>
        rcases Middle.hi_bit hb n a with z|z <;> omega
    have e : low hb (next b n) i = lower hb n i + upper hb n i := by
      clear fit
      induction i with
      | zero =>
        rw [(Guard.pal_iff hb _).mp pal 0 (by rw [(Middle.grows hb n pos).1]; omega),
          (Middle.grows hb n pos).2 rise,rise]
        rfl
      | succ i ih => exact (lemma_step i (by omega) (ih (by omega))).1
    exact ⟨e,(lemma_step i le e).2⟩
  exact (all j fit).2

theorem forbid {i : Nat} (radix : 3 ≤ b) (vi : i < width hb n) (vj : j < width hb n)
    (big : b ≤ pair hb n i) (nonzero : 0 < pair hb n j) (bad : pair hb n j ≠ b+1) :
    next b n ≠ rev b (next b n) := by
  intro pal
  have p := Middle.positive hb (n:=n) (by omega)
  rcases Middle.bit hb (n:=n) (j:=0) with h|h
  · have := (Guard.ordinary_pal hb p h).mp pal i vi
    omega
  · have := tall hb radix p h pal vj
    omega

/-- In base three a growing hit can only follow another palindrome.
For b > 3 the maximal pair itself prevents a growing hit. -/
theorem max_excludes (radix : 3 ≤ b) (fit : j < width hb n)
    (mx : pair hb n j = 2*(b-1)) (prev : b = 3 → n ≠ rev b n) :
    next b n ≠ rev b (next b n) := by
  by_cases t : b = 3
  · intro pal
    have p := Middle.positive hb (n:=n) (by omega)
    rcases Middle.bit hb (n:=n) (j:=0) with h|h
    · have := (Guard.ordinary_pal hb p h).mp pal j fit
      omega
    · apply prev t
      apply (Guard.pal_iff hb n).mpr
      intro i hi
      have a := tall hb radix p h pal hi
      have : low hb n i < b := Middle.small hb _ _
      have : high hb n i < b := Middle.small hb _ _
      unfold pair at a
      omega
  exact forbid hb radix fit fit (by omega) (by omega) (by omega)

#print axioms Marker.tall
#print axioms Marker.max_excludes
end Marker
