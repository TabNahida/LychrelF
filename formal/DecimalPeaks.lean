import Init

/-!
A comparison takes twelve steps. D instead measures the number of
regular opposite sums at every individual step. The finite graph
provides a label for a cut with a path to a wrong first sum, and the
finite crossing calculation excludes a peak once the cut is deep
enough. These finite inputs are explicit hypotheses, not axioms.
-/
namespace DecimalPeaks

structure Horizon (w n T : Nat) (g D : Nat → Nat) : Prop where
  initial : g 0 = 0
  increasing : ∀ i j, i ≤ j → j ≤ T → g i ≤ g j
  growth : ∀ s, s < T → g (s+1) ≤ g s + 1
  depth : ∀ s, s ≤ T → n ≤ D s

/-- When u is the least regular depth still needed, the preceding cut
is min (D s) u. A strict change of cut requires a wrong first sum at s.
The label is finite on the marked states. -/
structure Prices (w n b T : Nat) (g D : Nat → Nat)
    (live : Nat → Nat → Prop) (F : Nat → Nat → Int) : Prop where
  upper : ∀ s u, live s u → F s u ≤ 8
  start : ∀ u, live 0 u → F 0 u + n ≤ (u : Int) + 7
  last : ∀ t, t ≤ T → D t + 10 ≤ b → 2 * D t + 18 ≤ w + g t →
    (∀ s, t ≤ s → s ≤ T → D t ≤ D s) → live t (D t) ∧ 0 ≤ F t (D t)
  step : ∀ s u, s < T → n ≤ u → u + 10 ≤ b → 2*u + 18 ≤ w + g s →
    live (s+1) u →
    let v := min (D s) u
    live s v ∧ F (s+1) u + v + 3 * (g (s+1) : Int) ≤ F s v + u + 3 * (g s : Int)

variable {w n b T : Nat} {g D : Nat → Nat}
  {live : Nat → Nat → Prop} {F : Nat → Nat → Int}

theorem charge (h : Horizon w n T g D) (p : Prices w n b T g D live F)
    (t : Nat) (ht : t ≤ T) (cut : D t + 10 ≤ b) (room : 2*D t+21 ≤ w+g t)
    (later : ∀ s, t ≤ s → s ≤ T → D t ≤ D s) :
    3*g t + n ≤ D t + 7 := by
  have go : ∀ k s, s + k = t →
      ∃ u, n ≤ u ∧ u ≤ D t ∧ live s u ∧
        3*(g t : Int) + u ≤ F s u + 3*(g s : Int) + D t := by
    intro k
    induction k with
    | zero =>
      intro s e
      have eq : s = t := by omega
      subst s
      obtain ⟨a,c⟩ := p.last t ht cut (by omega) later
      exact ⟨D t, h.depth t ht, Nat.le_refl _, a, by omega⟩
    | succ k ih =>
      intro s e
      obtain ⟨u,lo,hi,v,c⟩ := ih (s+1) (by omega)
      have up := p.upper _ _ v
      have slow := h.growth s (by omega)
      have space : 2*u + 18 ≤ w + g s := by omega
      obtain ⟨mark,cost⟩ := p.step s u (by omega) lo (by omega) space v
      have low := h.depth s (by omega)
      exact ⟨min (D s) u, by omega, by omega, mark, by omega⟩
  obtain ⟨u,_,_,v,c⟩ := go t 0 (by omega)
  have := p.start u v
  have := h.initial
  omega

/-- At width 2b+j require depth b-10-3 max(0,2-j). -/
def Strong (w b : Nat) (g D : Nat → Nat) (s : Nat) : Prop :=
  b ≤ D s + 10 + 3 * (2*b + 2 - (w + g s))

theorem allCuts (h : Horizon w n T g D) (p : Prices w n b T g D live F)
    (near : 3*w ≤ 5*b+n+9) :
    ∀ t, t ≤ T → Strong w b g D t := by
  have go : ∀ k t, k+t = T → Strong w b g D t := by
    intro k
    induction k using Nat.strongRecOn with
    | ind k ih =>
      intro t stop
      unfold Strong
      apply Nat.le_of_not_gt
      intro small
      have later : ∀ s, t ≤ s → s ≤ T → D t ≤ D s := by
        intro s ts st
        by_cases eq : s = t
        · subst s
          exact Nat.le_refl _
        have a := ih (T-s) (by omega) s (by omega)
        unfold Strong at a
        have := h.increasing t s ts st
        omega
      have := charge h p t (by omega) (by omega) (by omega) later
      omega
  intro t ht
  exact go (T-t) t (by omega)


/-- U starts a comparison to depth b, T is its end. The last
two fields are the separate short-middle and inverse tree tests. -/
structure Crossing (w a b U T : Nat) (g D : Nat → Nat) : Prop where
  endTime : T = U + 12
  atRound : U = 0 ∨ 12 ≤ U
  room : 2*b ≤ w + g U
  slow : ∀ i, i ≤ 12 → 4*g i ≤ i+3
  small : (∀ s, s ≤ T → Strong w b g D s) → w + g U ≤ 2*b+1 → U < 12
  tree : (∀ s, s ≤ T → Strong w b g D s) →
    ∀ i, i < U → g (i+1) = g i + 1 → w+g i = 2*b+1 →
      i+1 ≤ 12 ∧ (w+1 = 2*b → b ≤ a+10 → False)

theorem grows (h : Horizon w n T g D) {U x : Nat}
    (time : U ≤ T) (ends : x < g U) :
    ∃ i, i < U ∧ g i = x ∧ g (i+1) = g i + 1 := by
  induction U with
  | zero =>
    have := h.initial
    omega
  | succ i ih =>
    by_cases past : x < g i
    · obtain ⟨k, small, hit⟩ := ih (by omega) past
      exact ⟨k, by omega, hit⟩
    · have := h.growth i (by omega)
      exact ⟨i, by omega, by omega, by omega⟩

theorem wide {a U : Nat} (h : Horizon w n T g D)
    (p : Prices w n b T g D live F) (x : Crossing w a b U T g D)
    (low : n+2 = a) (thin : w < 2*b) :
    5*b + a + 8 ≤ 3*w := by
  apply Nat.le_of_not_gt
  intro near
  have strong := allCuts h p (by omega)
  have stop := x.endTime
  have depth := x.room
  have later : 12 ≤ U := by
    rcases x.atRound with eq | big
    · rw [eq,h.initial] at depth
      omega
    · exact big
  have next : 2*b+2 ≤ w+g U := by
    by_cases short : w + g U ≤ 2*b+1
    · have := x.small strong short
      omega
    · omega
  obtain ⟨i, hi, eq, up⟩ := grows h (U:=U) (x:=2*b+1-w) (by omega) (by omega)
  obtain ⟨limit,margin⟩ := x.tree strong i hi up (by omega)
  have := x.slow _ limit
  exact margin (by omega) (by omega)

/-- The numerical input tests all profiles up to the indicated
short gap. The fourth test also covers all longer runs. -/
def Census (w a b k m : Nat) : Prop :=
  w ≤ 2*a + m → 5*b + a + k ≤ 3*w

theorem peaks {a k m : Nat} (start : 2*a ≤ w)
    (short : Census w a b k m)
    (far : a+6 ≤ b → w < 2*b → 5*b+a+8 ≤ 3*w)
    (cases : (k=0 ∧ m=9) ∨ (k=3 ∧ m=9) ∨ (k=4 ∧ m=10) ∨
      (k=6 ∧ m=10) ∨ (k=8 ∧ m=14)) :
    5*b+a+k ≤ 3*w := by
  by_cases small : w ≤ 2*a + m
  · exact short small
  by_cases big : a+6 ≤ b
  · by_cases thin : w < 2*b
    · have := far big thin
      omega
    · omega
  · omega

theorem gap {a k M R : Nat} (positive : 1 ≤ R)
    (low : w ≤ M+2*a) (last : w+3*(R-1) ≤ M+2*b)
    (bound : 5*b+a+k ≤ 3*w) :
    15*R+2*k ≤ 6*M+15 := by
  omega

#print axioms charge
#print axioms allCuts
#print axioms wide
#print axioms peaks
#print axioms gap

end DecimalPeaks
