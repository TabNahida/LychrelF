import DecimalPhaseColumns
import PalColumns

/-! Five small states supplement the outer two sums. The state records
one piece of information about the third sum, or a forced next hit. -/
namespace DecimalAlternation
open DecimalPhase
open Guard.Budget (ten hiBound qBound lowEq highEq zeros)
open Middle (width next low high lower upper pair)
open Ordinary (orbit rev)
set_option maxHeartbeats 1000000

def hit (x : Nat) := if x = rev 10 x then 1 else 0

def valid (d x : Nat) :=
  (d = 1 → 9 ≤ C x) ∧ (d = 2 → C x = 18) ∧ (d = 3 → 10 ≤ C x) ∧
  (d = 4 → hit (next 10 x) = 1)

def update (a b h d : Nat) :=
  if a = 16 ∧ b = 9 ∧ h = 0 then 1
  else if d = 2 ∧ a = 14 ∧ b = 12 then 3 else 0

def accept (i a b h d : Nat) : Bool :=
  if i = 1 then decide (a = 11 ∧ (b = 0 ∨ b = 11))
  else decide (a < 10 ∧ b < 10 ∧ h = 0 ∧ d ≠ 3)

def after (i d : Nat) := if i = 1 then 4 else if d = 1 then 2 else 0

theorem start (x : Nat) : valid 0 x := by simp [valid]

theorem pairLimit {x : Nat} (p : 0 < x) (quiet : Guard.Clear ten x) (i : Nat) :
    pair ten x i < 10 ∧ pair ten (next 10 x) i = 2*pair ten x i := by
  have up (j : Nat) : upper ten x j = 0 := Guard.no_carry ten quiet (Nat.sub_le _ _)
  have same : width ten (next 10 x) = width ten x := by
    rw [(Middle.grows ten x p).1,up,Nat.add_zero]
  by_cases t : i < width ten x
  · have a := lowEq x i
    have b := highEq x i p
    simp only [Guard.no_carry ten quiet (Nat.le_of_lt t),Nat.add_zero,Nat.mod_eq_of_lt (quiet _ t)] at a
    simp only [up,Nat.add_zero,Nat.mod_eq_of_lt (quiet _ t)] at b
    refine ⟨quiet _ t,?_⟩
    change low ten (next 10 x) i + high ten (next 10 x) i = _
    rw [a.2,b.2]
    omega
  have h := zeros x i (by omega)
  have k := zeros (next 10 x) i (by omega)
  simp [pair,h,k]

theorem doubleHit {x : Nat} (p : 0 < x) (g : upper ten x 0 = 1)
    (pal : next 10 x = rev 10 (next 10 x)) :
    A x = 11 ∧ (B x = 0 ∨ B x = 11) ∧ hit (next 10 (next 10 x)) = 1 := by
  have h := PalSteps.jump (hb:=ten) (by decide) p g pal.symm
  have a := h.1 0 (Middle.width_pos ten p)
  have pos : 0 < A x := Nat.add_pos_right _ (Middle.leading ten p)
  have b : B x = 0 ∨ B x = 11 := by
    by_cases q : 1 < width ten x
    · exact h.1 1 q
    have w := zeros x 1 (by omega)
    exact Or.inl (by simp [B,pair,w])
  refine ⟨a.resolve_left (Nat.ne_of_gt pos),b,?_⟩
  have quiet : Guard.Clear ten (next 10 x) := by
    intro j lt
    have u : low ten (next 10 x) j ≤ 2 := by
      by_cases v : j < width ten x
      · have lowbit : lower ten x j ≤ 1 := Middle.bit_bound ten _ _
        have hb := hiBound x j
        have := (h.2 j v).2.1
        omega
      have w := (Middle.grows ten x p).1
      rw [show j = width ten (next 10 x)-1-0 by omega,←Guard.mirror ten _
        (show 0 < width ten (next 10 x) by omega)]
      exact Nat.le_trans (Nat.le_of_eq ((Middle.grows ten x p).2 g)) (by decide)
    have eq := PalSteps.equalEnds ten pal.symm j
    unfold pair
    omega
  unfold hit
  exact ite_eq_left (Guard.clear_pal ten quiet (n:=next 10 x) (by unfold next; omega))

theorem onHit {i x d : Nat} (p : 0 < x) (g : upper ten x 0 = i) (v : valid d x)
    (pal : next 10 x = rev 10 (next 10 x)) :
    accept i (A x) (B x) (upper ten x 2) d = true ∧ valid (after i d) (next 10 x) := by
  rcases Middle.bit ten (n:=x) (j:=0) with z|z
  · have q := (Guard.ordinary_pal ten p z).mp pal
    have a := (pairLimit p q 0).1
    have b := (pairLimit p q 1).1
    have c := pairLimit p q 2
    have h : upper ten x 2 = 0 := Guard.no_carry ten q (Nat.sub_le _ _)
    have e : i = 0 := by omega
    have t : d ≠ 3 := fun bad => Nat.not_lt.mpr (v.2.2.1 bad) c.1
    constructor
    · simp [accept,e,A,B,a,b,h,t]
    by_cases f : d = 1
    · have m := v.1 f
      simp [after,e,f,valid,C]
      unfold C at m
      omega
    simp [after,e,f,valid]
  have w := doubleHit p z pal
  have e : i = 1 := by omega
  constructor
  · simp [accept,e,w]
  simp [valid,after,e,w.2.2]

theorem onMiss {x d : Nat} (p : 0 < x) (v : valid d x) (miss : next 10 x ≠ rev 10 (next 10 x)) :
    d ≠ 4 ∧ valid (update (A x) (B x) (upper ten x 2) d) (next 10 x) := by
  constructor
  · intro q
    have h := v.2.2.2 q
    simp [hit,miss] at h
  unfold update
  split
  · rename_i e
    have z : gain (C x) (upper ten x 3) = 0 := (carry x 2 p).trans e.2.2
    have f := outC p
    rw [e.1,e.2.1] at f
    simp [valid]
    rw [←f]
    unfold third
    rw [z]
    simp [gain]
  split
  · rename_i e
    have c := v.2.1 e.1
    have upperBit := hiBound x 3
    have z : gain (C x) (upper ten x 3) = 1 := by unfold gain; omega
    have f := outC p
    rw [e.2.1,e.2.2] at f
    simp [valid]
    rw [←f]
    unfold third
    rw [z,c,ite_eq_left (show gain 14 (gain 12 1) = 1 by decide)]
    decide
  exact start _

end DecimalAlternation
