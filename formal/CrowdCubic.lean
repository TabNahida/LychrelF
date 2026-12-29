import CrowdScale

/-! Solve the second-order count using one linear combination of
the count and its first difference. All inequalities are integral. -/
namespace DecimalCrowds
open DecimalRoots
open DecimalTypical (Frame)
variable {x n t u : Nat} {v : Nat → Frame → Nat}

noncomputable def mass (x n t u : Nat) :=
  7*sheet x n t (u+10) hole - ((u-1)*sheet x n t (u+10) tip + 15*(u*n))

theorem combine_cost {B D H : Nat} (pos : 0<u)
    (ineq : 20*(u*B)+3*(u*(u*B)) ≤ 14*H+3*(u*(u*D))+15*(u*n)) :
    (3*u)*(7*(H+B)-(u*D+15*((u+1)*n))) ≤ (3*u+2)*(7*H-((u-1)*B+15*(u*n))) := by
  rw [Nat.mul_sub,Nat.mul_sub,Nat.add_mul (3*u) 2,Nat.add_mul (3*u) 2]
  have ub := Nat.mul_le_mul_right B pos
  have shift : (u-1)*B+B=u*B := by rw [Nat.sub_mul,Nat.one_mul]; omega
  have z := congrArg (fun i => u*i) shift
  simp only [Nat.mul_add,Nat.mul_assoc 3,Nat.succ_mul u n,
    Nat.mul_left_comm u 7,Nat.mul_left_comm u 15] at z ⊢
  omega

theorem mass_step (cert : Gauge v) (p : 0<x) (w : 2*n+2 ≤ W x) (pos : 0<u)
    (small : u+10<n) (t : Nat) :
    (3*u)*mass x n t (u+1) ≤ (3*u+2)*mass x n t u := by
  unfold mass
  rw [show u+1+10=u+10+1 by omega,sheet_split,Nat.add_sub_cancel]
  exact combine_cost pos (balance cert p w pos small t)

theorem cubic_step {a b : Nat} (pos : 0<u) (h : (u+1)*b ≤ (u+3)*a) :
    u^2*b^3 ≤ (u+3)^2*a^3 := by
  apply Nat.le_of_mul_le_mul_left (c:=(u+3)*u^2)
  · calc
      ((u+3)*u^2)*(u^2*b^3)
        ≤ (u+1)^3*(u^2*b^3) := Nat.mul_le_mul_right _ (bernoulli u 2)
      _ = u^2*((u+1)*b)^3 := by rw [Nat.mul_pow,Nat.mul_left_comm]
      _ ≤ u^2*((u+3)*a)^3 :=
          Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h 3)
      _ = ((u+3)*u^2)*((u+3)^2*a^3) := by
        rw [Nat.mul_pow,Nat.pow_succ (u+3) 2]
        ac_rfl
  · exact Nat.mul_pos (by omega) (Nat.pow_pos pos)

theorem cubic (cert : Gauge v) (p : 0<x) (w : 2*n+2 ≤ W x) (pos : 0<u)
    (small : u+10 ≤ n) (t : Nat) :
    4*(mass x n t u)^3 ≤ (3*u-1)^2*(mass x n t 1)^3 := by
  induction u with
  | zero => omega
  | succ u ih =>
    by_cases z : u=0
    · subst u; exact Nat.le_refl _
    have a := ih (by omega) (by omega)
    have e : (3*u-1+1)*mass x n t (u+1) ≤ (3*u-1+3)*mass x n t u := by
      rw [show 3*u-1+1=3*u by omega,show 3*u-1+3=3*u+2 by omega]
      exact mass_step cert p w (by omega) (by omega) t
    have g := cubic_step (by omega) e
    rw [show 3*u-1+3=3*(u+1)-1 by omega] at g
    apply Nat.le_of_mul_le_mul_left (c:=(3*u-1)^2) _ (Nat.pow_pos (by omega))
    calc
      _ = 4 * ((3*u-1)^2 * (mass x n t (u+1))^3) := by ac_rfl
      _ ≤ 4 * ((3*(u+1)-1)^2 * (mass x n t u)^3) :=
        Nat.mul_le_mul_left _ g
      _ = (3*(u+1)-1)^2 * (4*(mass x n t u)^3) := by ac_rfl
      _ ≤ (3*(u+1)-1)^2 * ((3*u-1)^2*(mass x n t 1)^3) :=
        Nat.mul_le_mul_left _ a
      _ = _ := by ac_rfl

#print axioms cubic
end DecimalCrowds
