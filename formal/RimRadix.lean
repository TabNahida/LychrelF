import RimFlux

/-! An exterior repetition determines the base by the carries alone. -/
namespace Rim.Panel
set_option maxHeartbeats 4000000
variable {b : Int} {g s t : Nat} (z : Panel b g)

def Closed (s t : Nat) : Prop :=
  s < t ∧ t ≤ z.len ∧ ∀ i, i < g → z.a s i = z.a t i

theorem unequal (h : z.Closed s t) : z.tally s ≠ z.tally t := by
  obtain ⟨lt,len,H⟩ := h
  unfold tally
  match t with
  | 0 => omega
  | 1 =>
    have hs : s=0 := by omega
    subst s
    have hu := H 0 z.count
    have v := z.first 0
    rw [z.start] at hu
    rw [← hu] at v
    simp [empty] at v
  | 2 =>
    suffices ∀ i, z.score i 2 < z.score i s from
      Int.ne_of_gt (sum_lt z.count this)
    intro i
    have := z.startScore i
    have e : z.score i 0 = 0 := rfl
    have hs : s=0 ∨ s=1 := by omega
    rcases hs with rfl|rfl <;> omega
  | n+3 =>
    rcases z.extreme n len with a | a
    · exact Int.ne_of_lt (sum_lt z.count fun i => (a i).1.2 s lt)
    · exact Int.ne_of_gt (sum_lt z.count fun i => (a i).1.2 s lt)

theorem identity (h : z.Closed s t) :
    3*(z.tally t-z.tally s) = (b-1)*(z.coeff t-z.coeff s) := by
  have w : z.weight s = z.weight t :=
    sum_eq (fun i hi => congrArg Side.weight (h.2.2 i hi))
  have a := z.total s (by unfold Closed at h; omega)
  have c := z.total t h.2.1
  rw [Int.mul_sub (b-1)]
  omega

theorem recover (h : z.Closed s t) :
    z.coeff t ≠ z.coeff s ∧
    b = 1 + 3*(z.tally t-z.tally s)/(z.coeff t-z.coeff s) := by
  have e := z.identity h
  have ne := z.unequal h
  have nz : z.coeff t-z.coeff s ≠ 0 := by
    intro zero
    rw [zero, Int.mul_zero] at e
    omega
  rw [Int.ediv_eq_of_eq_mul_left nz e]
  omega

theorem range (j : Nat) (hj : j ≤ z.len) :
    g*(1-2^(j-1)) ≤ z.tally j ∧ z.tally j ≤ g*(2^(j-1)-1) := by
  apply sum_cap g
  intro i
  cases j with
  | zero => simp [score]
  | succ j =>
    rw [Nat.succ_sub_one]
    exact z.scale i j hj

theorem ceiling (h : z.Closed s t) :
    b-1 ≤ 3*g*(2^(t-1)+2^(s-1)-2) := by
  have eq := z.identity h
  have ne := (z.recover h).1
  have hb := z.size
  have x := z.range t h.2.1
  have y := z.range s (by unfold Closed at h; omega)
  rw [Int.mul_sub, Int.mul_sub] at x y
  rw [Int.mul_sub,Int.mul_add,Int.mul_assoc,Int.mul_assoc]
  by_cases k : z.coeff s < z.coeff t
  · have u := Int.mul_le_mul_of_nonneg_left
      (show 1 ≤ z.coeff t-z.coeff s by omega) (show 0 ≤ b-1 by omega)
    rw [Int.mul_one] at u
    omega
  · have u := Int.mul_le_mul_of_nonneg_left
      (show z.coeff t-z.coeff s ≤ -1 by omega) (show 0 ≤ b-1 by omega)
    rw [Int.mul_neg,Int.mul_one] at u
    omega

#print axioms Rim.Panel.recover
#print axioms Rim.Panel.ceiling

end Rim.Panel
