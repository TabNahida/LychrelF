import RimRadix

/-! The signed tally grows exponentially, including when high and low
outgoing carries disagree. -/
namespace Rim.Panel
set_option maxHeartbeats 5000000
variable {b : Int} {g : Nat} (z : Panel b g)

theorem fourth (i : Nat) : z.score i 4 ≤ -3 := by
  have := z.startScore i
  have := (z.step 3 i (by have := z.depth; omega)).split z.size
  have := (z.step 2 i (by have := z.depth; omega)).split z.size
  have a := (z.step 2 (i+1) (by have := z.depth; omega)).bounds
  have u := (z.step 3 (i+1) (by have := z.depth; omega)).bounds
  have d := (z.step 3 i (by have := z.depth; omega)).bounds
  have := z.second i
  have := z.initial i
  have e : z.score i 3 = -2*z.score i 2 + z.change 2 i := rfl
  rw [score]
  simp only [change, jump, Side.ok, Nat.reduceAdd] at *
  omega

theorem lowerScale (i j : Nat) (hj : j+3 ≤ z.len) :
    z.score i (j+3) ≤ -(2^j+1) ∨ 2^j+1 ≤ z.score i (j+3) := by
  induction j using Nat.strongRecOn with
  | ind j step =>
    match j with
    | 0 =>
      have := z.startScore i
      simp only [Nat.reduceAdd, Int.pow_zero]
      omega
    | 1 =>
      have := z.fourth i
      simp only [Nat.reduceAdd, Int.pow_one]
      omega
    | j+2 =>
      have h := step j (by omega) (by omega)
      have p := step (j+1) (by omega) (by omega)
      rw [Int.pow_succ] at p
      have := z.penalty (j+3) i (by omega)
      have := z.small (j+4) i (by omega)
      have := z.small (j+3) i (by omega)
      have a : z.score i (j+4) = -2*z.score i (j+3) + z.change (j+3) i := rfl
      have d : z.score i (j+5) = -2*z.score i (j+4) + z.change (j+4) i := rfl
      have pos : 0 < (2:Int)^j := Int.pow_pos (by decide)
      rw [Int.pow_succ _ (j+1), Int.pow_succ _ j]
      simp only [Nat.add_assoc, Nat.reduceAdd] at *
      omega

theorem grow (j : Nat) (hj : j+3 ≤ z.len) :
    z.tally (j+3) ≤ -(g*(2^j+1)) ∨ g*(2^j+1) ≤ z.tally (j+3) := by
  have pos : 0 < (2:Int)^j := Int.pow_pos (by decide)
  rcases z.extreme j (by omega) with h | h
  · right
    apply (sum_cap (hi := 2^(j+2)-1) g ?_).1
    intro i
    have := (h i).1.1
    have := z.lowerScale i j (by omega)
    have := (z.scale i (j+2) (by omega)).2
    simp only [Nat.add_assoc, Nat.reduceAdd] at *
    omega
  · left
    rw [← Int.mul_neg]
    apply (sum_cap (lo := 1-2^(j+2)) g ?_).2
    intro i
    have := (h i).1.1
    have := z.lowerScale i j (by omega)
    have := (z.scale i (j+2) (by omega)).1
    simp only [Nat.add_assoc, Nat.reduceAdd] at *
    omega

theorem corridor (k : Nat) (hk : k ≤ z.len) :
    -2*(g:Int) ≤ z.weight k ∧ z.weight k ≤ g*(b+1) := by
  rw [Int.mul_comm (-2)]
  apply sum_cap
  intro i
  have h : (z.a k i).ok b := by
    cases k with
    | zero => exact (z.step 0 i (by have := z.depth; omega)).bounds.1
    | succ k => exact (z.step k i (by omega)).bounds.2.1
  unfold Side.ok at h
  unfold Side.weight
  omega

end Rim.Panel
