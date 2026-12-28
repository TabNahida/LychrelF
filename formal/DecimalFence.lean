import MarkerBound

/-!
A marker starts with k zero sums, ends with a nonzero sum, and contains
no second copy of the initial k zeros. Two such markers of the same
length cannot overlap, even when their internal paths differ.
-/
namespace DecimalTypical
open Marker.Count (hits Separate avoid block)

structure Fenced (k w : Nat) (P : List Nat → Bool) : Prop where
  positive : 0 < k
  fit : k < w
  first : ∀ u : List Nat, u.length = w → P u = true → ∀ i, i < k → u[i]? = some 0
  last : ∀ u : List Nat, u.length = w → P u = true → u[w-1]? ≠ some 0
  other : ∀ u : List Nat, u.length = w → P u = true → ∀ j, 0 < j → j+k ≤ w →
    ∃ i, i < k ∧ u[j+i]? ≠ some 0

variable {k w : Nat} {P : List Nat → Bool}

theorem disjoint (f : Fenced k w P) : Separate w P := by
  intro l h j hj hw
  apply Bool.eq_false_iff.mpr
  intro e
  simp only [hits,Bool.and_eq_true,decide_eq_true_eq] at h e
  have a : (l.take w).length = w := by rw [List.length_take]; omega
  have b : ((l.drop j).take w).length = w := by rw [List.length_take]; omega
  have zero (i : Nat) (s : i < k) (u : j+i < w) :
      (l.take w)[j+i]? = some 0 := by
    have v := f.first _ b e.2 i s
    rw [List.getElem?_take_of_lt (by omega : i < w),List.getElem?_drop] at v
    rwa [List.getElem?_take_of_lt u]
  by_cases short : w ≤ j+k
  · have t := zero (w-1-j) (by omega) (by omega)
    rw [show j+(w-1-j) = w-1 by omega] at t
    exact f.last _ a h.2 t
  obtain ⟨i,s,d⟩ := f.other _ a h.2 j hj (by omega)
  exact d (zero i s (by omega))

theorem all_positions (A : List Nat) (f : Fenced k w P) (n : Nat) :
    (A.length ^ w)^n * avoid A w P (w-1+n) ≤
      A.length^(w-1+n) * (A.length^w - block A w P)^n :=
  Marker.Count.sliding A P (by have := f.fit; omega) (disjoint f) n

#print axioms DecimalTypical.disjoint
#print axioms DecimalTypical.all_positions
end DecimalTypical
