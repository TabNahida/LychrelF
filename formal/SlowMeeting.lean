import SlowStay

/-! Exact intersection test. Delays and iteration numbers may be different. -/
namespace Slow
open Shift Middle
set_option maxHeartbeats 2300000
variable {b r x y h k t s j : Nat} {hb : 1<b}

theorem Test.align (a : Test hb r h x) (c : Test hb r k y) (pow : 2^r=b)
    (w : width hb x=width hb y) (eq : atTime b x t=atTime b y s) : s≤t := by
  apply Classical.byContradiction;intro bad
  let i := (t+1)*(r+1)
  have d : t<i := Nat.le_mul_of_pos_right (t+1) (Nat.zero_lt_succ r)
  have z := congrArg (fun n => atTime b n (i-t)) eq
  change atTime b (atTime b x t) (i-t) = atTime b (atTime b y s) (i-t) at z
  let u := s+(i-t)-1
  have lt : i≤u := by unfold u;omega
  rw [← sum,← sum,show t+(i-t)=i by omega,show s+(i-t)=u+1 by unfold u;omega] at z
  change atTime b x i = next b (atTime b y u) at z
  have p := pos (b:=b) (c.strict pow).1 u
  have g := (grows hb _ p).1
  have zero : low hb (next b (atTime b y u)) 0=0 := by
    rw [← z]; exact (a.phase pow (t+1)).2.2.1
  rw [finalCarry hb p zero,← z] at g
  have l : width hb (atTime b y i)≤width hb (atTime b y u) := mono hb y lt
  have e : width hb (atTime b x i)=width hb x+(t+1) := (a.phase pow (t+1)).1
  have f : width hb (atTime b y i)=width hb y+(t+1) := (c.phase pow (t+1)).1
  omega

theorem Test.disjoint (a : Test hb r h x) (c : Test hb r k y) (pow : 2^r=b)
    (w : width hb x=width hb y) (eq : atTime b x t=atTime b y s) : t=s ∧ x=y := by
  have e := Nat.le_antisymm (c.align a pow w.symm eq.symm) (a.align c pow w eq)
  subst s
  refine ⟨rfl,?_⟩
  let d := (t+1)*k*h
  have m := Nat.mul_pos (Nat.zero_lt_succ t) c.2.1
  have n := Nat.mul_pos (Nat.zero_lt_succ t) a.2.1
  have l := (a.repeat pow m).2.2
  have q := (c.repeat pow n).2.2
  rw [Nat.mul_right_comm (t+1) h k,← w] at q
  have vt : t+1≤d := Nat.le_trans (Nat.le_mul_of_pos_right _ c.2.1)
    (Nat.le_mul_of_pos_right _ a.2.1)
  have le : t≤2*d*(r+1) := Nat.le_trans (by omega : t≤2*d)
    (Nat.le_mul_of_pos_right _ (by omega))
  have same : atTime b x (2*d*(r+1))=atTime b y (2*d*(r+1)) := by
    obtain ⟨i,m⟩ := Nat.exists_eq_add_of_le le
    rw [m,sum,sum b y,eq]
  change Match b (width hb x-2) d x (atTime b x (2*d*(r+1))) at l
  rw [same] at l
  exact Nat.eq_of_mul_eq_mul_left (Nat.pow_pos (by omega : 0<b) (n:=d))
    (Nat.add_right_cancel (Eq.trans (Eq.symm l) q))

theorem Test.meeting (a : Test hb r h x) (c : Test hb r k y) (pow : 2^r=b)
    (w : width hb y=width hb x+j) :
    atTime b x t=atTime b y s ↔ t=s+j*(r+1) ∧ sample b r x j=y := by
  constructor
  · intro eq
    have q := a.stay pow j
    have l := (a.phase pow j).1.trans w.symm
    have z : atTime b (sample b r x j) t=atTime b y (s+j*(r+1)) := by
      unfold sample
      rw [← sum,Nat.add_comm (j*(r+1)) t,sum b x t,sum b y,eq]
    exact q.disjoint c pow l z
  · rintro ⟨rfl,v⟩
    unfold sample at v
    rw [Nat.add_comm s,sum,v]

#print axioms Test.meeting
end Slow
