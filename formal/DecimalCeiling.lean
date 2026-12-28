import Init

/-!
A seven-pair computation gives one implication for an arbitrary path.
An independent finite calculation rules out the terminal configuration.
This file propagates the implication to arbitrary depth and time, under
those two hypotheses. D measures the prefix of regular opposite sums.
-/
namespace DecimalCeiling

structure Interval (w n T : Nat) (g D : Nat → Nat) : Prop where
  initial : g 0 = 0
  increasing : ∀ i j, i ≤ j → j ≤ T → g i ≤ g j
  growth : ∀ i, i < T → g (i+1) ≤ g i + 1
  floor : ∀ i, i ≤ T → n ≤ D i
  width : ∀ i, i ≤ T → 2 * D i ≤ w + g i

/-- Three increases before the selected time, a fixed cut from then
on, and seven regular pairs at the final time force the next sum. -/
def Passage (w n T : Nat) (g D : Nat → Nat) : Prop :=
  ∀ m t, n ≤ m → t ≤ T → m + 3 ≤ n + g t → 2*m + 14 ≤ w + g t →
    m + 7 ≤ D T →
    (∀ s, s ≤ t → g t ≤ g s + 3 → g s < g t → m + 1 + g s ≤ D s + g t) →
    (∀ s, s ≤ T → g t ≤ g s → m ≤ D s) →
    m + 1 ≤ D t

/-- The thirteen-digit test begins just before an increase, with
phase three modulo four. At the first and third increases the required
depth rises by one. No later time can supply another six pairs while
both of these retained pairs still agree. -/
def Terminal (w T : Nat) (g D : Nat → Nat) : Prop :=
  ∀ p d, p < T → g (p+1) = g p + 1 → 2*d + 13 = w + g p →
    34 ≤ d → g p + 3 ≤ g T →
    (∀ s, p ≤ s → s ≤ T →
      d ≤ D s ∧ (g p < g s → d + 1 ≤ D s) ∧
      (g p + 3 ≤ g s → d + 2 ≤ D s)) →
    D T < d + 8

variable {w n T : Nat} {g D : Nat → Nat}

theorem ramp (h : Interval w n T g D) (step : Passage w n T g D)
    (m t : Nat) (ht : t ≤ T) (delay : m + 3 ≤ n + g t)
    (room : 2*m + 14 ≤ w + g t) (last : m + 7 ≤ D T) :
    m + 1 ≤ D t := by
  induction m using Nat.strongRecOn generalizing t with
  | ind m ih =>
    by_cases small : m < n
    · have := h.floor t ht
      omega
    apply step m t (by omega) ht delay room last
    · intro s st back less
      by_cases few : m + g s < g t
      · omega
      have r := ih (m + g s - g t) (by omega) s (by omega) (by omega) (by omega) (by omega)
      omega
    · intro s st later
      by_cases empty : m = 0
      · omega
      have r := ih (m-1) (by omega) s st (by omega) (by omega) (by omega)
      omega

theorem crossing (h : Interval w n T g D) (x : Nat) (big : x < g T) :
    ∃ p, p < T ∧ g p = x ∧ g (p+1) = g p + 1 := by
  have go : ∀ j, j ≤ T → x < g j → ∃ p, p < j ∧ g p = x ∧ g (p+1) = g p + 1 := by
    intro j
    induction j with
    | zero =>
      intro _ z
      have := h.initial
      omega
    | succ j ih =>
      intro hj z
      by_cases late : x < g j
      · obtain ⟨p, hp, r⟩ := ih (by omega) late
        exact ⟨p, by omega, r⟩
      · have := h.growth j (by omega)
        exact ⟨j, by omega, by omega, by omega⟩
  exact go T (by omega) big

theorem ceiling (h : Interval w n T g D) (step : Passage w n T g D)
    (stop : Terminal w T g D) (deep : 37 ≤ n) (gap : 2*n + 9 ≤ w) :
    n + D T + 4 ≤ w := by
  apply Nat.le_of_not_gt
  intro big
  have wT := h.width T (by omega)
  obtain ⟨p, hp, atp, next⟩ := crossing h (w-2*n-9) (by omega)
  let d := w-n-11
  have level : d + 11 + n = w := by unfold d; omega
  have paths : ∀ s, p ≤ s → s ≤ T →
      d ≤ D s ∧ (g p < g s → d + 1 ≤ D s) ∧
      (g p + 3 ≤ g s → d + 2 ≤ D s) := by
    intro s a b
    have mono := h.increasing p s a b
    constructor
    · have := ramp h step (d-1) s b (by omega) (by omega) (by omega)
      omega
    constructor
    · intro rise
      exact ramp h step d s b (by omega) (by omega) (by omega)
    · intro rise
      exact ramp h step (d+1) s b (by omega) (by omega) (by omega)
  have := stop p d hp next (by omega) (by omega) (by omega) paths
  omega

theorem comparison (h : Interval w n T g D) (step : Passage w n T g D)
    (stop : Terminal w T g D) {a b : Nat} (depth : 71 ≤ a)
    (start : 2*a ≤ w) (minimum : n+6 = a) (peak : b ≤ D T+6) :
    a+b ≤ w+8 := by
  have := ceiling h step stop (by omega) (by omega)
  omega

#print axioms ramp
#print axioms crossing
#print axioms ceiling
#print axioms comparison
end DecimalCeiling
