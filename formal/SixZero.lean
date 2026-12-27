import SixNormal

/-! A zero final digit forces the exceptional Mersenne input. -/
namespace SmallShift.Six
open Shift
set_option maxHeartbeats 4000000
variable {b m a c e f h w H J R y z : Nat}
variable (v : Six b m 1 a c w e f h H J R y z)
include v

theorem lastZero : h=1 ∧ y+1=b ∧ b=m+a ∧
    ((e=0 ∧ f=0 ∧ H+1=b) ∨ (e=1 ∧ f=1 ∧ H=0)) := by
  have eq := v.size
  have top := v.top
  have l := v.l
  have p := v.out
  have u := v.u
  have bit := v.v
  have d := v.digit
  rw [Nat.mul_one] at eq
  have a : h=1 := by
    by_cases z : h=0
    · rw [z,Nat.mul_zero] at p;omega
    omega
  rw [a,Nat.mul_one] at p
  rcases (show e=0 ∨ e=1 by omega) with t|t <;>
    rw [t] at top <;> simp only [Nat.mul_one,Nat.mul_zero] at top <;> omega

theorem lowBranch (ei : e=0) (fi : f=0) (hh : H+1=b) : R+1=b := by
  obtain ⟨l,q,eq,_⟩ := v.lastZero
  have sz := v.big
  have wt := v.right
  have ct := v.center
  have near := v.near
  have t := v.partialSum
  have s := v.endSum
  have p := v.middle
  have t2 := congrArg (m*·) v.adjacent
  have a1 := congrArg (m*·) hh
  have a2 := congrArg (b*·) eq
  rw [ei] at t
  rw [fi,l] at s t2
  simp only [Nat.mul_add,Nat.mul_one,Nat.mul_zero,Nat.zero_add,Nat.add_zero] at t s p t2 a1 a2
  rw [Nat.mul_comm m b] at a1
  have eq2 : R+b*(c+c)+2*m=b*(b+w+1)+w := by
    simp only [Nat.mul_add,Nat.mul_one]
    omega
  have low : a+w≤R := by
    have lb := Nat.mul_le_mul_right (a+w) (show m≤b by omega)
    rw [Nat.mul_add,Nat.mul_add b] at lb
    apply Nat.le_of_mul_le_mul_left _ (show 0<m by omega)
    rw [Nat.mul_add m a]
    omega
  have de : b+w+1=c+c+2 := by
    by_cases u : b+w+1≤c+c+1
    · have up := Nat.mul_le_mul_left b u
      rw [Nat.mul_add b (c+c),Nat.mul_one] at up
      omega
    by_cases high : c+c+3≤b+w+1
    · have up := Nat.mul_le_mul_left b high
      rw [Nat.mul_add b (c+c)] at up
      omega
    omega
  rw [de,Nat.mul_add b (c+c)] at eq2
  have dig : R=2*a+w := by omega
  rw [dig,Nat.mul_add,Nat.mul_left_comm m 2] at t
  have x1 := congrArg (fun d => d*a) eq
  have x2 := congrArg (fun d => d*w) eq
  simp only [Nat.add_mul] at x1 x2
  rw [Nat.mul_comm m a] at x1 t
  have balance : 2*a*(a+w+1)+m=2*a*m+(a+w+1) := by
    rw [Nat.mul_assoc 2,Nat.mul_assoc 2 a m]
    simp only [Nat.mul_add,Nat.mul_one]
    omega
  have exactSum : a+w+1=m := by
    by_cases zero : a=0
    · rw [zero,Nat.mul_zero,Nat.zero_mul,Nat.zero_mul] at balance
      omega
    have pos : 0<2*a-1 := by omega
    apply Nat.eq_of_mul_eq_mul_left pos
    rw [Nat.mul_comm (2*a-1),Nat.mul_comm (2*a-1) m,Nat.mul_sub_left_distrib,
       Nat.mul_sub_left_distrib m,Nat.mul_one,Nat.mul_one,Nat.mul_comm _ (2*a),
       Nat.mul_comm m (2*a)]
    omega
  omega

theorem highBranch (ei : e=1) (fi : f=1) (hh : H=0) : False := by
  obtain ⟨l,q,eq,_⟩ := v.lastZero
  have sz := v.big
  have wt := v.right
  have near := v.near
  have t := v.partialSum
  have s := v.endSum
  have p := v.middle
  have t2 := v.adjacent
  rw [ei] at t
  rw [fi,l] at s t2
  rw [hh,show J=R by omega] at p
  simp only [Nat.mul_add,Nat.mul_one,Nat.zero_add] at t s p
  have eq2 : R+b*(c+c)+m=b*(a+w)+w := by
    simp only [Nat.mul_add]
    omega
  have de : a+w=c+c+1 := by
    by_cases u : a+w≤c+c
    · have up := Nat.mul_le_mul_left b u
      omega
    by_cases high : c+c+2≤a+w
    · have up := Nat.mul_le_mul_left b high
      rw [Nat.mul_add b (c+c)] at up
      omega
    omega
  rw [de,Nat.mul_add b (c+c),Nat.mul_one] at eq2
  have dig : R=a+w := by omega
  rw [dig,Nat.mul_add m] at t
  have x1 := congrArg (fun d => d*a) eq
  have x2 := congrArg (fun d => d*w) eq
  simp only [Nat.add_mul] at x1 x2
  have bal : a*(c+c+2)=c+1 := by
    rw [show c+c+2=a+w+1 by omega,Nat.mul_add,Nat.mul_add a a,Nat.mul_one]
    omega
  by_cases az : a=0
  · rw [az,Nat.zero_mul] at bal;omega
  have lo := Nat.mul_le_mul_right (c+c+2) (show 1≤a by omega)
  rw [Nat.one_mul] at lo
  omega

theorem forced :
    b+1=2*m ∧ e=0 ∧ H+1=b ∧ J+2=b ∧ R+1=b ∧ a+1=m := by
  obtain ⟨l,q,eq,g⟩ := v.lastZero
  rcases g with ⟨ei,fi,hh⟩|⟨ei,fi,hh⟩
  · have low := v.lowBranch ei fi hh
    have u := v.big
    have h := v.adjacent
    have t := v.edge.top rfl (by omega) (by omega)
    omega
  exact (v.highBranch ei fi hh).elim

#print axioms forced
end SmallShift.Six
