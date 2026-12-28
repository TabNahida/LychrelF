import CrowdRows
/-! Integer-only solution of the scale recurrence. The index l counts
how many extra columns precede the rightmost position of a block. -/
namespace DecimalCrowds
open DecimalRoots
variable {x n t l : Nat}

theorem budget (p : 0<x) (w : n+l ≤ W x) (t : Nat) :
    11*l*totalAt x n t l tip ≤ 10*totalAt x n t l hole + 5*l*n := by
  let z := totalAt x n t l tip
  let f := totalAt x n t l free
  have c : (l/2+1)*z ≤ 5*(l/2+1)*n+5*f := columns p w t
  have a : l*z ≤ 5*l*n+10*f := by
    by_cases le : z≤5*n
    · have u := Nat.mul_le_mul_left l le
      rw [Nat.mul_left_comm,Nat.mul_assoc 5] at *
      omega
    have d := Nat.mul_le_mul_right (z-5*n) (show l≤2*(l/2+1) by omega)
    rw [Nat.mul_sub, Nat.mul_assoc 2, Nat.mul_sub,
        Nat.mul_left_comm l 5, Nat.mul_left_comm (l/2+1) 5] at d
    rw [Nat.mul_assoc 5] at c
    rw [Nat.mul_assoc 5]
    omega
  have u : f+l*z ≤ totalAt x n t l hole := rows x n t l
  rw [Nat.mul_assoc 11]
  change 11*(l*z) ≤ _
  omega

noncomputable def surplus (x n t l : Nat) :=
  totalAt x n t l hole - 5*l*n

theorem start (p : 0<x) (w : n≤W x) (t : Nat) :
    surplus x n t 1 ≤ 6*totalAt x n t 0 hole := by
  have u := columns (l:=0) p w t
  have v := rows x n t 0
  simp only [Nat.zero_div,Nat.zero_add,Nat.one_mul,Nat.zero_mul,Nat.add_zero] at u v
  unfold surplus
  rw [splitArea x n t 0]
  omega

theorem ratio (p : 0<x) (w : n+l ≤ W x) (t : Nat) :
    (11*l)*surplus x n t (l+1) ≤ (11*l+10)*surplus x n t l := by
  let a := totalAt x n t l hole
  let b := totalAt x n t l tip
  have u : 11*l*b ≤ 10*a+5*l*n := budget p w t
  have v : a ≤ a-5*l*n + 5*l*n := by omega
  have d := Nat.mul_le_mul_left (11*l) v
  rw [Nat.mul_add] at d
  unfold surplus
  rw [splitArea,Nat.mul_sub,Nat.mul_add,Nat.add_mul (11*l) 10,
      Nat.mul_add 5 l 1,Nat.add_mul (5*l) _,Nat.mul_add (11*l) (5*l*n),
      Nat.mul_one, Nat.mul_assoc 11 l (5*n),
      Nat.mul_left_comm l 5]
  rw [Nat.mul_assoc 5] at u
  change 11*l*a+11*l*b-(11*l*(5*l*n)+11*(5*(l*n))) ≤
         11*l*(a-5*l*n)+10*(a-5*l*n)
  simp only [Nat.mul_assoc 5 l n] at d v ⊢
  omega

theorem bernoulli (u k : Nat) : (u+(k+1))*u^k ≤ (u+1)^(k+1) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have a := Nat.mul_le_mul_right (u+1) ih
    rw [Nat.pow_succ (u+1) (k+1)]
    apply Nat.le_trans _ a
    rw [Nat.pow_succ u k,Nat.mul_comm (u^k) u,← Nat.mul_assoc,
        Nat.mul_right_comm (u+(k+1)) (u^k) (u+1)]
    apply Nat.mul_le_mul_right
    rw [Nat.mul_add, Nat.add_mul, Nat.add_mul (u) (k+1), Nat.mul_one,Nat.succ_mul (k+1) u]
    omega

theorem powerStep {u a b : Nat} (pos : 0<u) (h : (u+1)*b ≤ (u+11)*a) :
    u^10*b^11 ≤ (u+11)^10*a^11 := by
  apply Nat.le_of_mul_le_mul_left (c:=(u+11)*u^10)
  · calc
      ((u+11)*u^10)*(u^10*b^11)
        ≤ (u+1)^11*(u^10*b^11) := Nat.mul_le_mul_right _ (bernoulli u 10)
      _ = u^10*((u+1)*b)^11 := by rw [Nat.mul_pow,Nat.mul_left_comm]
      _ ≤ u^10*((u+11)*a)^11 :=
          Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h 11)
      _ = ((u+11)*u^10)*((u+11)^10*a^11) := by
        rw [Nat.mul_pow,Nat.pow_succ (u+11) 10]
        ac_rfl
  · exact Nat.mul_pos (by omega) (Nat.pow_pos pos)

theorem energy (p : 0<x) (w : n+l ≤ W x) (t : Nat) (pos : 1≤l) :
    10^10*(surplus x n t l)^11 ≤
    (11*l-1)^10*(6*totalAt x n t 0 hole)^11 := by
  induction l with
  | zero => omega
  | succ l ih =>
    by_cases z : l=0
    · subst l
      exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (start p (by omega) t) 11)
    have u := ih (by omega) (by omega)
    have e : (11*l-1+1)*surplus x n t (l+1) ≤
        (11*l-1+11)*surplus x n t l := by
      rw [show 11*l-1+1=11*l by omega,show 11*l-1+11=11*l+10 by omega]
      exact ratio p (by omega) t
    have g := powerStep (by omega) e
    rw [show 11*l-1+11=11*(l+1)-1 by omega] at g
    apply Nat.le_of_mul_le_mul_left (c:=(11*l-1)^10) _ (Nat.pow_pos (by omega))
    calc
      _ = 10^10 * ((11*l-1)^10 * (surplus x n t (l+1))^11) := by ac_rfl
      _ ≤ 10^10 * ((11*(l+1)-1)^10 * (surplus x n t l)^11) :=
        Nat.mul_le_mul_left _ g
      _ = (11*(l+1)-1)^10 * (10^10*(surplus x n t l)^11) := by ac_rfl
      _ ≤ (11*(l+1)-1)^10 * ((11*l-1)^10*(6*totalAt x n t 0 hole)^11) :=
        Nat.mul_le_mul_left _ u
      _ = _ := by ac_rfl

#print axioms energy

#print axioms ratio
#print axioms powerStep
end DecimalCrowds
