import PairHit

/-! Single-step detection and its connection to both avoidance conventions. -/
namespace PairRule
open Ordinary
variable {b n : Nat} {hb : 1 < b}

theorem quiet (p : 0 < n) :
    (growth hb n = 0 ∧ Pal b (next b n)) ↔ Flat hb n :=
  ⟨fun h => flat_of p h.1 h.2,fun h => ⟨(flat_to p h).1,(flat_to p h).2.1⟩⟩

theorem overflow (p : 0 < n) (base : 3 ≤ b) :
    (growth hb n = 1 ∧ Pal b (next b n)) ↔ Tall hb n :=
  ⟨fun h => (tall_of p base h.1 h.2).1,fun h => ⟨(tall_to p h).1,(tall_to p h).2.1⟩⟩

theorem one_step (hb : 1 < b) (p : 0 < n) (base : 3 ≤ b) :
    Pal b (next b n) ↔ Flat hb n ∨ Tall hb n := by
  rw [← quiet p,← overflow p base]
  have := (sizes hb n).1
  constructor
  · intro h
    rcases (show growth hb n=0 ∨ growth hb n=1 by omega) with e|e
    · exact Or.inl ⟨e,h⟩
    · exact Or.inr ⟨e,h⟩
  · exact fun h => h.elim And.right And.right

theorem exclusive (p : 0 < n) (a : Flat hb n) : ¬Tall hb n := by
  intro t
  have := (flat_to p a).1
  have := (tall_to p t).1
  omega

def Blocked (hb : 1 < b) (n : Nat) :=
  (∃ i, b ≤ q hb n i) ∧ (∃ j, q hb n j ≠ 0 ∧ q hb n j ≠ b+1)

theorem no_hit (hb : 1 < b) (p : 0 < n) (base : 3 ≤ b) :
    next b n ≠ rev b (next b n) ↔ Blocked hb n := by
  change ¬Pal b (next b n) ↔ _
  rw [one_step hb p base]
  simp only [Flat,Tall,Blocked,not_or,Classical.not_forall,Nat.not_lt]

theorem positive (hb : 1 < b) (p : 0 < n) (base : 3 ≤ b) :
    (∀ t, 0 < t → orbit b n t ≠ rev b (orbit b n t)) ↔
    ∀ t, Blocked hb (orbit b n t) := by
  constructor
  · intro h t
    exact (no_hit hb (increasing hb p t).1 base).mp (h (t+1) (by omega))
  · rintro h (_|t) l
    · omega
    · exact (no_hit hb (increasing hb p t).1 base).mpr (h t)

theorem strict (hb : 1 < b) (p : 0 < n) (base : 3 ≤ b) :
    Coded.Lychrel hb n ↔ n ≠ rev b n ∧ ∀ t, Blocked hb (orbit b n t) := by
  rw [equivalence hb,← positive hb p base]
  constructor
  · exact fun v => ⟨v.2 0,fun i _ => v.2 i⟩
  · rintro ⟨e,v⟩
    refine ⟨p,?_⟩
    rintro (_|t)
    · exact e
    · exact v _ (by omega)

theorem output_bound (p : 0 < n) (t : Tall hb n) (j : Nat) :
    x hb (next b n) j ≤ 2 := by
  have e := (tall_to p t).2.2 j
  have := bit hb n j
  unfold flag at e
  split at e <;> omega

#print axioms PairRule.quiet
#print axioms PairRule.overflow
#print axioms PairRule.one_step
#print axioms PairRule.exclusive
#print axioms PairRule.no_hit
#print axioms PairRule.positive
#print axioms PairRule.strict
#print axioms PairRule.output_bound
end PairRule
