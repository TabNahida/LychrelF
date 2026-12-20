import MidRun
import EarlyEleven

/-! Characterizations for the first eleven records under both conventions.
The inclusive deadline is one step earlier in each case. -/
namespace FourPhase.Middle
open Orbit Early

def deadline : Nat → Nat
  | 5 => 5
  | 6 => 7
  | 7 => 9
  | 8 => 10
  | 9 => 11
  | 10 => 15
  | 11 => 17
  | j => j-1

def profile (n : Nat) : Nat → Prop
  | 5 => Fifth n
  | 6 => Sixth n
  | 7 => Seventh n
  | 8 => Eighth n
  | 9 => hit n = 1 ∧ Gaps 1 4 (x n)
  | 10 | 11 => hit n = 1 ∧ Gaps 1 4 (x n) ∧ NoFive (x n)
  | j => hit n = 1 ∧ ∀ i, 2^(j-1) * x n i < 10

theorem gap4 {f : Seq} : Wide f ↔ Gaps 1 4 f := by
  rw [wide_iff]
  constructor
  · rintro ⟨b,m⟩
    refine ⟨fun i => by have := b i; omega,fun i j x y a => ?_⟩
    obtain ⟨c,d,e⟩ := m i (by have := b i; omega)
    by_cases h : i+4 ≤ j
    · exact h
    rcases (show j=i+1 ∨ j=i+2 ∨ j=i+3 by omega) with rfl|rfl|rfl <;> omega
  · rintro ⟨b,m⟩
    refine ⟨fun i => by have := b i; omega,fun i a => ?_⟩
    have z (j : Nat) (h : i < j) (u : j < i+4) : f j = 0 := by
      exact Classical.byContradiction (fun l => (Nat.not_le.mpr u) (m i j (by omega) l h))
    exact ⟨z _ (by omega) (by omega),z _ (by omega) (by omega),z _ (by omega) (by omega)⟩

theorem nine_plus {n : Nat} (p : 0 < n) :
    (visits n 11 = 9 ↔ profile n 9) ∧
    (visits n 15 = 10 ↔ profile n 10) ∧
    (visits n 17 = 11 ↔ profile n 11) := by
  have z {t r : Nat} (a : Day 0 t r) : visits n t = r ↔ r ≤ visits n t :=
    ⟨fun h => Nat.le_of_eq h.symm,fun h => (inclusive p a h).2.1⟩
  rw [z (show Day 0 11 9 by unfold Day; decide),z (show Day 0 15 10 by unfold Day; decide),
      z (show Day 0 17 11 by unfold Day; decide),(first_nine p).1,
      (first_both p).1,(first_both p).2]
  simp only [profile,Tenth,Ninth,gap4,and_assoc,and_self]

theorem first_eleven {n j : Nat} (p : 0 < n) (l : 1 ≤ j) (r : j ≤ 11) :
    visits n (deadline j) = j ↔ profile n j := by
  obtain ⟨a,b,c,d⟩ := five_to_eight p
  obtain ⟨e,f,g⟩ := nine_plus p
  rcases (show j=1 ∨ j=2 ∨ j=3 ∨ j=4 ∨ j=5 ∨ j=6 ∨ j=7 ∨ j=8 ∨ j=9 ∨ j=10 ∨ j=11
    by omega) with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact uninterrupted p 0
  · exact uninterrupted p 1
  · exact uninterrupted p 2
  · exact uninterrupted p 3
  · exact a
  · exact b
  · exact c
  · exact d
  · exact e
  · exact f
  · exact g

theorem all_positive {n j : Nat} (p : 0 < n) (l : 1 ≤ j) (r : j ≤ 11) :
    hits n (deadline j+1) = j ↔ profile (next n) j := by
  rw [← passed (n:=n) (deadline j)]
  exact first_eleven (later p) l r

#print axioms FourPhase.Middle.gap4
#print axioms FourPhase.Middle.nine_plus
#print axioms FourPhase.Middle.first_eleven
#print axioms FourPhase.Middle.all_positive
end FourPhase.Middle
