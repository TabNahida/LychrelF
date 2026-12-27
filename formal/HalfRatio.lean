import HalfLimit

/-! An integer check of the geometric bound, including the finite prefix.
    The constant-cost transient vertices also obey the same comparison. -/
namespace Half.Time
set_option maxHeartbeats 30000000
set_option maxRecDepth 100000

theorem example44 : 2 * budget 44 + 5 = 292133 := by decide +kernel

theorem ratios : (∀ i ∈ List.range 71, size plans 35 i*100000 ≤ size plans 34 i*170617) ∧
    size plans 34 0 = 258742030 := by decide +kernel

theorem step {x y : Nat → Nat} (h : ∀ k, x k * 100000 ≤ y k * 170617) (ps : Paths) :
    max 1 (peak x ps)*100000 ≤ max 1 (peak y ps)*170617 := by
  have c (i : Nat) : cost x i * 100000 ≤ cost y i * 170617 := by
    cases i with
    | zero => rw [cost,cost];decide
    | succ i => exact h i
  have bound {a b c d : Nat} (u : a*100000 ≤ c*170617) (v : b*100000 ≤ d*170617) :
      max a b * 100000 ≤ max c d * 170617 := by
    rcases Nat.le_total a b with i|i
    · rw [Nat.max_eq_right i]
      exact Nat.le_trans v (Nat.mul_le_mul_right _ (Nat.le_max_right _ _))
    rw [Nat.max_eq_left i]
    exact Nat.le_trans u (Nat.mul_le_mul_right _ (Nat.le_max_left _ _))
  have t (l : List Nat) : total x l * 100000 ≤ total y l * 170617 := by
    induction l with
    | nil => simp [total]
    | cons i l ih => rw [total,total,Nat.add_mul,Nat.add_mul];exact Nat.add_le_add (c i) ih
  have a : peak x ps * 100000 ≤ peak y ps * 170617 := by
    induction ps with
    | nil => simp [peak]
    | cons l ps ih =>
      rw [peak,peak]
      exact bound (t l) ih
  exact bound (by decide) a

theorem ratio (n k : Nat) :
    size plans (34+n+1) k*100000 ≤ size plans (34+n) k*170617 := by
  induction n generalizing k with
  | zero =>
    by_cases d : k<71
    · exact ratios.1 _ (List.mem_range.mpr d)
    have f (j : Nat) : size plans (j+1) k=1 := by
      rw [size,show plans k=⟨1,[],[],[]⟩ by unfold plans;rw [ite_eq_right d]]
      rfl
    rw [f,f]
    decide
  | succ n ih =>
    exact step ih (plans k).tops

theorem geometric (n : Nat) :
    size plans (34+n) 0 * 100000^n ≤ 258742030 * 170617^n := by
  induction n with
  | zero => simp [ratios.2]
  | succ n ih =>
    have h := Nat.mul_le_mul_right (100000^n) (ratio n 0)
    have t := Nat.mul_le_mul_right 170617 ih
    rw [Nat.mul_assoc,Nat.mul_assoc,Nat.mul_comm 100000,Nat.mul_comm 170617,
        ←Nat.mul_assoc,←Nat.mul_assoc] at h
    rw [Nat.pow_succ,Nat.pow_succ,←Nat.mul_assoc,←Nat.mul_assoc]
    exact Nat.le_trans h t

#print axioms example44
#print axioms geometric
end Half.Time
