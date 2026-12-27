import RimStart

/-! A scalar recurrence at each time slot. A correction of size
two forces a matching split on the previous layer. -/
namespace Rim.Panel
set_option maxHeartbeats 6000000
variable {b : Int} {g : Nat} (z : Panel b g)

def score (i : Nat) : Nat → Int
  | 0 => 0
  | k+1 => -2*score i k + z.change k i

theorem penalty (j i : Nat) (hj : j+1 < z.len) :
    (z.change (j+1) i = 2 → 0 ≤ z.change j i) ∧
    (z.change (j+1) i = -2 → z.change j i ≤ 0) ∧
    -3 ≤ z.change (j+1) i - z.change j i ∧ z.change (j+1) i - z.change j i ≤ 3 := by
  have x := (z.step j i (by omega)).split z.size
  have y := (z.step (j+1) i (by omega)).split z.size
  have r := (z.step (j+1) (i+1) (by omega)).bounds
  have h := (z.step (j+1) i (by omega)).bounds
  have a := z.small j i (by omega)
  have d := z.small (j+1) i (by omega)
  unfold Side.ok at r h
  unfold change jump at *
  omega

theorem startScore (i : Nat) :
    z.score i 1 = 0 ∧ z.score i 2 = -1 ∧ 2 ≤ z.score i 3 := by
  have := z.initial i
  simp only [score]
  omega

theorem scale (i j : Nat) (hj : j+1 ≤ z.len) :
    1-2^j ≤ z.score i (j+1) ∧ z.score i (j+1) ≤ 2^j-1 := by
  induction j using Nat.strongRecOn with
  | ind j step =>
    match j with
    | 0 => have := z.startScore i; simp only [Nat.reduceAdd, Int.pow_zero]; omega
    | 1 => have := z.startScore i; simp only [Nat.reduceAdd, Int.pow_one]; omega
    | j+2 =>
      have ih := step (j+1) (by omega) (by omega)
      have old : 1-2^j ≤ z.score i (j+1) ∧ z.score i (j+1) ≤ 2^j-1 := by
        exact step j (by omega) (by omega)
      have := z.penalty (j+1) i (by omega)
      have := z.small (j+1+1) i (by omega)
      have prev := z.small (j+1) i (by omega)
      have eq : z.score i (j+1+1) = -2*z.score i (j+1) + z.change (j+1) i := rfl
      rw [score, Int.pow_succ, Int.pow_succ]
      rw [Int.pow_succ] at ih
      simp only [Nat.add_assoc, Nat.reduceAdd] at *
      omega

def Peak (i t : Nat) : Prop :=
  2 ≤ z.score i t ∧ ∀ k, k<t → z.score i k < z.score i t
def Pit (i t : Nat) : Prop :=
  z.score i t < 0 ∧ ∀ k, k<t → z.score i t < z.score i k

theorem extreme (n : Nat) (hn : n+3 ≤ z.len) :
    (∀ i, z.Peak i (n+3) ∧ z.Pit i (n+2)) ∨
    (∀ i, z.Pit i (n+3) ∧ z.Peak i (n+2)) := by
  induction n with
  | zero =>
    left
    intro i
    have h := z.startScore i
    have h0 : z.score i 0 = 0 := rfl
    change z.Peak i 3 ∧ z.Pit i 2
    refine ⟨⟨h.2.2, ?_⟩, (by omega), ?_⟩
    · intro k hk
      have : k=0 ∨ k=1 ∨ k=2 := by omega
      rcases this with rfl|rfl|rfl <;> omega
    · intro k hk
      have : k=0 ∨ k=1 := by omega
      rcases this with rfl|rfl <;> omega
  | succ n ih =>
    have go (i : Nat) :
        -5 ≤ z.score i (n+4)-4*z.score i (n+2) ∧
        z.score i (n+4)-4*z.score i (n+2) ≤ 5 ∧
        z.score i (n+4) ≤ 2-2*z.score i (n+3) := by
      have t := z.penalty (n+2) i (by omega)
      have := z.small (n+2) i (by omega)
      have := z.small (n+3) i (by omega)
      have eq : z.score i (n+3) = -2*z.score i (n+2)+z.change (n+2) i := rfl
      have eq' : z.score i (n+4) = -2*z.score i (n+3)+z.change (n+3) i := rfl
      simp only [Nat.add_assoc, Nat.reduceAdd] at t
      omega
    change (∀ i, z.Peak i (n+4) ∧ z.Pit i (n+3)) ∨
           (∀ i, z.Pit i (n+4) ∧ z.Peak i (n+3))
    rcases ih (by omega) with h | h
    · right
      intro i
      obtain ⟨x,y⟩ := h i
      have := go i
      have vx := x.1
      have vy := y.1
      refine ⟨⟨by omega, ?_⟩, x⟩
      intro k hk
      by_cases r : k < n+2
      · have := y.2 k r
        omega
      have : k=n+2 ∨ k=n+3 := by omega
      rcases this with rfl|rfl <;> omega
    · left
      intro i
      obtain ⟨x,y⟩ := h i
      have := go i
      have vx := x.1
      have vy := y.1
      refine ⟨⟨by omega, ?_⟩, x⟩
      intro k hk
      by_cases r : k < n+2
      · have := y.2 k r
        omega
      have : k=n+2 ∨ k=n+3 := by omega
      rcases this with rfl|rfl <;> omega

end Rim.Panel
