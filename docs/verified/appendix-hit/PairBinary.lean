import PairRule

/-!
The binary exception. A state s=4*l+2*h+p stores the low and high
carries and the next required palindrome digit. The path must start
at 3 and terminate at 0 in the zero padding. -/
namespace PairRule.Binary
theorem hb : 1 < 2 := by decide

def Arc (s d v : Nat) :=
  s < 8 ∧ v < 8 ∧ d+s/4 = 2*(v/4)+s%2 ∧ d+v/2%2 = 2*(s/2%2)+v%2

def Rising (n : Nat) :=
  ∃ u : Nat → Nat, u 0=3 ∧ (∃ k, ∀ i, k ≤ i → u i=0) ∧
    ∀ i, Arc (u i) (q hb n i) (u (i+1))

variable {n : Nat}

theorem terminal (n i : Nat) (h : len hb n ≤ i) : high hb n i=0 := by
  rw [high,show len hb n-i=0 by omega]; rfl

theorem path_of (p : 0 < n) (g : growth hb n=1) (m : Pal 2 (next 2 n)) :
    Rising n := by
  let u (i : Nat) := 4*carry hb n i + 2*high hb n i + x hb (next 2 n) i
  have eq := (pal_iff hb _).mp m
  have z (j : Nat) : u j < 8 ∧ u j/4 = carry hb n j ∧ u j/2%2 = high hb n j ∧
      u j%2 = x hb (next 2 n) j := by
    have := low_small hb (next 2 n) j
    have := bit hb n j
    have : high hb n j ≤ 1 := bit hb n _
    unfold u; omega
  refine ⟨u,?_,⟨len hb n+1,?_⟩,?_⟩
  · unfold u
    rw [carry,(start hb p).1,eq,(start hb p).2 g,g]
  · intro i l
    have w := (sizes hb n).2
    have d : x hb (next 2 n) i = 0 := pad _ (show len hb (next 2 n) ≤ i by omega)
    have c : carry hb n i=0 := by
      cases i with
      | zero => rfl
      | succ i =>
        have z : (Coded.digits hb n).length ≤ i := by unfold len at l; omega
        have u := bit hb n i
        rw [carry,q,x,y,pad _ z,pad _ (by rw [List.length_reverse]; exact z)]
        omega
    unfold u; rw [c,terminal n i (by omega),d]
  · intro i
    have a := column hb n i
    have b := other hb n i
    rw [g,←eq] at b
    have := z i
    have := z (i+1)
    unfold Arc; omega

theorem path_to (p : 0 < n) (m : Rising n) :
    growth hb n=1 ∧ Pal 2 (next 2 n) := by
  obtain ⟨u,s,⟨k,t⟩,a⟩ := m
  have l (i : Nat) : u i/4 = carry hb n i ∧ u i%2 = x hb (next 2 n) i := by
    have carry_eq (j : Nat) : u j/4 = carry hb n j := by
      induction j with
      | zero => rw [s,carry]
      | succ j ih =>
        have := (a j).2.2.1
        rw [carry]; omega
    have := (a i).2.2.1
    have := carry_eq i
    have := carry_eq (i+1)
    have := column hb n i
    have := low_small hb (next 2 n) i
    omega
  have r (i : Nat) : u i/2%2 = high hb n i := by
    suffices ∀ d j, k + len hb n ≤ j+d → u j/2%2 = high hb n j from
      this (k+len hb n) i (by omega)
    intro d
    induction d with
    | zero =>
      intro j h
      rw [t j (by omega),terminal n j (by omega)]
    | succ d ih =>
      intro j h
      have := ih (j+1) (by omega)
      have := (a j).2.2.2
      have := other hb n j
      have := high_small hb (next 2 n) (j+growth hb n)
      omega
  have g : growth hb n=1 := by
    have := r 0
    have := (start hb p).1
    omega
  refine ⟨g,(pal_iff hb _).mpr ?_⟩
  funext i
  rw [← (l i).2]
  cases i with
  | zero => rw [s,(start hb p).2 g]
  | succ j =>
    have := r j
    have := r (j+1)
    have := (a j).2.2.2
    have e := other hb n j
    rw [g] at e; omega

theorem all (p : 0 < n) :
    Pal 2 (next 2 n) ↔ Flat hb n ∨ Rising n := by
  rw [← quiet p]
  constructor
  · intro h
    have := (sizes hb n).1
    by_cases a : growth hb n = 0
    · exact Or.inl ⟨a,h⟩
    · exact Or.inr (path_of p (by omega) h)
  · exact fun h => h.elim And.right (fun e => (path_to p e).2)

theorem exception :
    next 2 6 = 9 ∧ Pal 2 (next 2 6) ∧ ¬Flat hb 6 ∧ ¬Tall hb 6 := by
  have z : next 2 6 = 9 ∧ Pal 2 (next 2 6) ∧ q hb 6 0 = 1 ∧ q hb 6 1 = 2 := by
    simp [next,Pal,Ordinary.rev,Ordinary.revAcc,q,x,y,Coded.digits,digit]
  exact ⟨z.1,z.2.1,fun a => by have := a 1; omega,fun a => by have := a 0; omega⟩

#print axioms PairRule.Binary.path_of
#print axioms PairRule.Binary.path_to
#print axioms PairRule.Binary.all
#print axioms PairRule.Binary.exception
end PairRule.Binary
