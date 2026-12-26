import SevenLength

/-!
A single run cannot occupy almost all digits forever in base seven.
The estimates below also hold for orbits continued past palindromes.
-/
namespace Seven
open Ordinary (orbit)

def Run (n a b : Nat) : Prop :=
  ∃ d, ∀ j, a ≤ j → j+b < width n → low n j = d

/-- A constant run after ignoring a low places and b high places. -/
theorem run_aligned {n a b W : Nat} (long : 2*W+2 ≤ width n)
    (ends : max a b ≤ W) (run : Run n a b) : Aligned W n := by
  obtain ⟨d,h⟩ := run
  refine ⟨by omega,?_⟩
  intro j le lt
  have u := h W (by omega) (by omega)
  have v := h j (by omega) (by omega)
  have w := h (width n-1-j) (by omega) (by omega)
  rw [high,Middle.high,Middle.reflected _ (show j < width n by omega)]
  exact ⟨v.trans u.symm,w.trans u.symm⟩

/-- No assumptions on the initial digits other than positivity and size. -/
theorem interruption {m W : Nat} (pos : 0 < m) (start : width m ≤ 2*W+2) :
    ∃ t, t ≤ 17*W+9 ∧ 2*W+2 ≤ width (orbit 7 m t) ∧
      2*width (orbit 7 m t) ≤ 15*W+10 ∧ ¬ Aligned W (orbit 7 m t) := by
  obtain ⟨s,bs,ws⟩ := cross pos (2*W+2) start
  obtain ⟨t,bt,fail⟩ := escapes (orbit 7 m s) W
  refine ⟨s+t,by omega,?_⟩
  rw [shift]
  have a := longer (orbit 7 m s) t
  have b := (length_bounds (Ordinary.increasing (b:=7) (by decide) pos s).1 t).2
  exact ⟨by omega,by omega,fail⟩

def Broken (n : Nat) : Prop :=
  ∀ a b, Run n a b → 2*width n < 15*max a b

theorem recurrent {m : Nat} (pos : 0 < m) (T : Nat) :
    ∃ t, T ≤ t ∧ t ≤ T+17*(width (orbit 7 m T)/2)+9 ∧ Broken (orbit 7 m t) := by
  let n := orbit 7 m T
  let W := width n/2
  have p : 0 < n := (Ordinary.increasing (b:=7) (by decide) pos T).1
  obtain ⟨t,u,v,w,fail⟩ := interruption (W:=W) p (by unfold W; omega)
  refine ⟨T+t,by omega,by change T+t ≤ T+17*W+9; omega,?_⟩
  rw [shift]
  intro a b run
  have large : W < max a b := by
    apply Classical.byContradiction
    intro small
    exact fail (run_aligned v (by omega) run)
  change 2*width (orbit 7 n t) < 15*max a b
  omega

/-- At arbitrarily late times every constant run has length less than
13/15 of the word. For equal end widths this improves to 11/15. -/
theorem fractions {m : Nat} (pos : 0 < m) (T : Nat) :
    ∃ t, T ≤ t ∧ ∀ a b, a+b ≤ width (orbit 7 m t) → Run (orbit 7 m t) a b →
      15*(width (orbit 7 m t)-(a+b)) < 13*width (orbit 7 m t) ∧
      (a = b → 15*(width (orbit 7 m t)-(a+b)) < 11*width (orbit 7 m t)) := by
  obtain ⟨t,ht,_,all⟩ := recurrent pos T
  refine ⟨t,ht,?_⟩
  intro a b fit run
  have := all a b run
  omega

#print axioms Seven.interruption
#print axioms Seven.recurrent
#print axioms Seven.fractions
end Seven
