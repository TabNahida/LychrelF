import MaximumCross

/-!
Two numbers sharing their outer pairs need not have the same width.
A sum at least b forces the carry sent out of that high column. This
lets us control how much of an all-maximal end can be affected by
arbitrary digits further inside.
-/
namespace Guard
open Coded
open Middle (width low high lower upper pair next)
variable {b : Nat} (hb : 1 < b)

def Same (n x k : Nat) : Prop :=
  ∀ j, j < k → low hb n j = low hb x j ∧ high hb n j = high hb x j

def Ends (n k : Nat) : Prop :=
  k ≤ width hb n ∧ ∀ j, j < k → low hb n j = b-1 ∧ high hb n j = b-1

variable {n x k : Nat}

theorem Same.pairs (e : Same hb n x k) {j : Nat} (h : j < k) :
    pair hb n j = pair hb x j := by
  unfold pair
  rw [(e j h).1,(e j h).2]

theorem Same.lowCarry (e : Same hb n x k) {j : Nat} (h : j ≤ k) :
    lower hb n j = lower hb x j := by
  induction j with
  | zero => rfl
  | succ j ih =>
    change (pair hb n j + lower hb n j)/b = (pair hb x j + lower hb x j)/b
    rw [Same.pairs hb e h,ih (by omega)]

theorem explode {j : Nat} (fit : j < width hb n) (q : b ≤ pair hb n j) :
    upper hb n j = 1 := by
  have a := Middle.high_column hb n j fit
  have y : high hb (next b n) (j+upper hb n 0) < b := Middle.small hb _ _
  rcases Middle.hi_bit hb n j with s|s <;> omega

theorem Same.highCarry (e : Same hb n x k) (u : k ≤ width hb n)
    (v : k ≤ width hb x) (force : upper hb n k = upper hb x k)
    {j : Nat} (h : j ≤ k) : upper hb n j = upper hb x j := by
  by_cases last : j = k
  · rwa [last]
  have c := Same.highCarry e u v force (j:=j+1) (by omega)
  have p := Same.pairs hb e (j:=j) (by omega)
  have a := Middle.high_column hb n j (by omega)
  have d := Middle.high_column hb x j (by omega)
  have y : high hb (next b n) (j+upper hb n 0) < b := Middle.small hb _ _
  have z : high hb (next b x) (j+upper hb x 0) < b := Middle.small hb _ _
  rcases Middle.hi_bit hb n j with s|s <;> rcases Middle.hi_bit hb x j with t|t <;> omega
termination_by k-j
decreasing_by omega

/-- Even if the innermost low digits differ, a forced carry makes
one more high digit agree at a growth step. -/
theorem high_transfer (e : Same hb n x k) (u : k < width hb n)
    (v : k < width hb x) (q : b ≤ pair hb n k) (p : b ≤ pair hb x k) :
    upper hb n 0 = upper hb x 0 ∧
    ∀ j, j < k+upper hb x 0 → high hb (next b n) j = high hb (next b x) j := by
  have seed : upper hb n k = upper hb x k := by rw [explode hb u q,explode hb v p]
  have carries := fun j hj => Same.highCarry hb e (by omega) (by omega) seed (j:=j) hj
  have same := carries 0 (by omega)
  refine ⟨same,fun j hj => ?_⟩
  by_cases start : j < upper hb x 0
  · have : upper hb x 0 ≤ 1 := Middle.bit_bound hb _ _
    rw [show j = 0 by omega,
        (Middle.grows hb n (Middle.positive hb (by omega))).2 (by omega),
        (Middle.grows hb x (Middle.positive hb (by omega))).2 (by omega)]
  let i := j-upper hb x 0
  have lt : i < k := by unfold i; omega
  have a := Middle.high_column hb n i (by omega)
  have d := Middle.high_column hb x i (by omega)
  rw [Same.pairs hb e lt,carries (i+1) lt,carries i (by omega),same] at a
  rw [show j = i+upper hb x 0 by unfold i; omega]
  omega

theorem low_transfer (e : Same hb n x k) {j : Nat} (h : j < k) :
    low hb (next b n) j = low hb (next b x) j := by
  have a := Middle.low_column hb n j
  have d := Middle.low_column hb x j
  exact Nat.add_left_cancel (a.symm.trans (by rw [Same.pairs hb e h, Same.lowCarry hb e (j:=j) (by omega), d, Same.lowCarry hb e (j:=j+1) h]))

/-- For a damaged pair, track the deficit from the maximal sum. -/
theorem damage (e : Same hb n x k) (u : k < width hb n)
    (q : b ≤ pair hb n k) (p : pair hb x k = 2*(b-1))
    (a : low hb (next b x) k = b-1) :
    low hb (next b n) k + (b-1) = pair hb n k ∧
    (upper hb n 0 = 0 → pair hb n k ≤ high hb (next b n) k + b) := by
  have l := Middle.low_column hb x k
  have : lower hb x k ≤ 1 := Middle.bit_bound hb _ _
  have c : lower hb x k = 1 := by
    rcases Middle.lo_bit hb x (k+1) with s|s <;> omega
  have r := Middle.low_column hb n k
  rw [Same.lowCarry hb e (Nat.le_refl _),c] at r
  have z : low hb (next b n) k < b := Middle.small hb _ _
  constructor
  · rcases Middle.lo_bit hb n (k+1) with s|s <;> omega
  · intro g
    have f := Middle.high_column hb n k u
    simp only [g,Nat.add_zero,explode hb u q,Nat.mul_one] at f
    omega

end Guard
