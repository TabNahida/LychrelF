import GuardCopy

/-!
Decimal columns beyond the last digit are zero. These lemmas let the
same two- and three-pair tables apply to short words and to overlapping
ends.
-/
namespace Guard.Budget
open Middle (width low high pair upper lower next)
theorem ten : 1 < 10 := by decide

theorem hiBound (x i : Nat) : upper ten x i < 2 := by
  have : upper ten x i ≤ 1 := Middle.bit_bound ten _ _
  omega

theorem qBound (x i : Nat) : pair ten x i < 19 := by
  have a : high ten x i < 10 := Middle.small ten _ _
  have b : low ten x i < 10 := Middle.small ten _ _
  unfold pair
  omega

theorem zeros (x i : Nat) (le : width ten x ≤ i) : low ten x i = 0 ∧ high ten x i = 0 := by
  have a : (Coded.digits ten x).length ≤ i := le
  have b : (Coded.digits ten x).reverse.length ≤ i := by simpa
  simp [low,high,Middle.atPos,List.getElem?_eq_none a,List.getElem?_eq_none b]

theorem beyond (x i : Nat) (le : width ten x ≤ i) : upper ten x i = 0 := by
  simp only [upper,show width ten x-i = 0 by omega,Middle.carry]

theorem col (x i : Nat) (p : 0 < x) :
    pair ten x i + upper ten x (i+1) = 10*upper ten x i + high ten (next 10 x) (i+upper ten x 0) := by
  by_cases inside : i < width ten x
  · exact Middle.high_column ten x i inside
  have step : width ten (next 10 x) = width ten x + upper ten x 0 := (Middle.grows ten x p).1
  have a := zeros x i (by omega)
  have b := zeros (next 10 x) (i+upper ten x 0) (by omega)
  rw [b.2,beyond x i (by omega),beyond x (i+1) (by omega)]
  simp [pair,a]

theorem highEq (x i : Nat) (p : 0 < x) :
    upper ten x i = (pair ten x i + upper ten x (i+1))/10 ∧
    high ten (next 10 x) (i+upper ten x 0) = (pair ten x i + upper ten x (i+1))%10 := by
  have b : high ten (next 10 x) (i+upper ten x 0) < 10 := Middle.small ten _ _
  have := col x i p
  omega

theorem lowEq (x i : Nat) :
    lower ten x (i+1) = (pair ten x i + lower ten x i)/10 ∧
    low ten (next 10 x) i = (pair ten x i + lower ten x i)%10 := by
  have a : pair ten x i + lower ten x i = 10*lower ten x (i+1) + low ten (next 10 x) i := Middle.low_column ten x i
  have b : low ten (next 10 x) i < 10 := Middle.small ten _ _
  omega

theorem equalRise {n x k : Nat} (s : Copies ten n x k)
    (ok : 0 < k ∨ upper ten n (width ten x + k) = 0) : upper ten n 0 = upper ten x 0 := by
  have stop : upper ten n (width ten x) = upper ten x (width ten x) := by
    rw [beyond x _ (by omega)]
    by_cases eq : k = 0
    · subst k
      exact ok.resolve_left (by omega)
    have := s.room
    exact barrier ten (by omega) (s.blank _ (by omega) (by omega))
  exact Same.highCarry ten s.same (Nat.le_trans (Nat.le_add_right _ k) s.room)
    (Nat.le_refl _) stop (by omega)

theorem atStart {n x k : Nat} (s : Copies ten n x k) :
    lower ten n (width ten x) = upper ten x 0 := by
  rw [Same.lowCarry ten s.same (Nat.le_refl _)]
  simp [upper,lower]

theorem blankLow {n x k j : Nat} (s : Copies ten n x k)
    (lo : width ten x ≤ j) (hi : j ≤ width ten x+k) (ok : width ten x < j ∨ upper ten x 0 = 0) : lower ten n j = 0 := by
  by_cases eq : width ten x = j
  · subst j
    exact (atStart s).trans (ok.resolve_left (by omega))
  have a := (low_zero ten (s.blank (j-1) (by omega) (by omega))).1
  rwa [show j-1+1 = j by omega] at a

theorem fringe {n x k : Nat} (s : Copies ten n x k) (pos : 0 < k) :
    high ten (next 10 n) (width ten x+k-1+upper ten n 0) = upper ten n (width ten x+k) := by
  have room := s.room
  have z := s.blank (width ten x+k-1) (by omega) (by omega)
  have a := col n (width ten x+k-1) (Middle.positive ten (by omega))
  rw [show width ten x+k-1+1 = width ten x+k by omega] at a
  have b : upper ten n (width ten x+k-1) = 0 := barrier ten (by omega) z
  change pair ten n (width ten x+k-1) = 0 at z
  omega

theorem keep {n x k : Nat} (s : Copies ten n x k) (e : upper ten x 0 = 0)
    (h : upper ten n (width ten x+k) = 0) : Copies ten (next 10 n) (next 10 x) k := by
  have rise := (equalRise s (Or.inr h)).trans e
  have wx : width ten (next 10 x) = width ten x + upper ten x 0 := (Middle.grows ten x s.pos).1
  have len : 0 < width ten x := Middle.width_pos ten s.pos
  have room := s.room
  have nn : 0 < n := Middle.positive ten (by omega)
  have wn : width ten (next 10 n) = width ten n + upper ten n 0 := (Middle.grows ten n nn).1
  have px := s.pos
  cases k with
  | zero =>
    refine ⟨by unfold next; omega, by omega, ?_, by intro j; omega⟩
    intro j lt
    have inside : j < width ten x := by omega
    refine ⟨low_transfer ten s.same inside, ?_⟩
    have stop : upper ten n (width ten x) = upper ten x (width ten x) := h.trans (beyond x _ (by omega)).symm
    have atPair := Same.pairs ten s.same inside
    have c := Same.highCarry ten s.same (Nat.le_trans (Nat.le_add_right _ 0) room)
      (Nat.le_refl _) stop (j:=j) (by omega)
    have d := Same.highCarry ten s.same (Nat.le_trans (Nat.le_add_right _ 0) room)
      (Nat.le_refl _) stop (j:=j+1) inside
    have a := col n j nn
    have b := col x j px
    rw [atPair, c, d, rise] at a
    rw [e] at b
    exact Nat.add_left_cancel (a.symm.trans b)
  | succ k =>
    have t := Copies.step ten s
    refine ⟨t.pos,by omega,t.same,?_⟩
    intro j lo hi
    by_cases small : j < width ten (next 10 x)+k
    · exact t.blank j lo small
    have eq : j = width ten x+(k+1)-1 := by omega
    have z := (low_zero ten (s.blank j (by omega) (by omega))).2
    have l := blankLow s (j:=j) (by omega) (by omega) (Or.inr e)
    have a := fringe s (by omega)
    rw [rise,Nat.add_zero,←eq,h] at a
    change low ten (next 10 n) j + high ten (next 10 n) j = 0
    rw [a,z,l]
end Guard.Budget
