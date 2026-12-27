import SlowPeriod

/-! Turn a long affine return into a ring of equal-width samples. Each
    edge takes two rounds and inserts a single pair of exterior digits.
    If the ring is constant then the original input passes the shortest test. -/
namespace Slow
open Shift Middle RunShell
set_option maxHeartbeats 2600000
variable {b r x i j h : Nat} {hb : 1<b} {u : Slice}

theorem View.extend (z : View b 0 x u) (hb : 1<b) (i : Nat) :
    View b 0 (expand b 0 u i).val ((tile b 0).copies b u i) :=
  ⟨z.small,copies_ok hb (smallTile hb 0) z.sound i,rfl⟩

theorem layer (hb : 1<b) (z : View b 0 x u) (i : Nat) :
    Match b (width hb (expand b 0 u i).val-2) 1 (expand b 0 u i).val
      (expand b 0 u (i+1)).val := by
  have t := (z.extend hb i).formula hb 1
  unfold expand at t ⊢
  rw [copies_add,Nat.add_comm 1] at t
  exact t

structure Circuit (hb : 1<b) (r h D : Nat) (U : Nat → Nat) : Prop where
  closed : U h=U 0
  sized : ∀ i, i≤h → width hb (U i)=D
  passes : ∀ i, Test hb r h (U i)
  edge : ∀ i, i<h → Match b (width hb (U (i+1))-2) 1 (U (i+1)) (sample b r (U i) 2)

theorem Test.circuit (a : Test hb r h x) (pow : 2^r=b) :
    ∃ U, Circuit hb r h (width hb x+2*h) U ∧ U 0=sample b r x (2*h) := by
  obtain ⟨u,v,z⟩ := run hb pow a.1 a.2.1 a.2.2
  let U i := sample b r (expand b 0 u (h-i)).val (2*i)
  have test (n : Nat) : Test hb r h (expand b 0 u n).val := by
    refine ⟨by have := (v.info hb n).2.1;omega,a.2.1,?_⟩
    rw [(z n).hit]
    have t := (v.extend hb n).formula hb h
    unfold expand at t ⊢
    rw [copies_add,Nat.add_comm h n] at t
    exact t
  have zero : U 0=sample b r x (2*h) := by
    have q := (z 0).hit
    rw [v.eq,Nat.zero_add] at q
    unfold U sample
    rw [Nat.mul_zero,Nat.zero_mul]
    exact q.symm
  refine ⟨U,⟨?_,fun i d => ?_,fun i => (test _).stay pow _,fun i d => ?_⟩,zero⟩
  · rw [zero]
    unfold U
    rw [Nat.sub_self,v.eq]
  · have t := ((test (h-i)).phase pow (2*i)).1
    rw [(v.info hb _).2.1] at t
    have q := (v.basic hb).1
    unfold U
    omega
  · obtain ⟨l,o⟩ := a.phase pow (2*(i+1))
    have s := a.1
    obtain ⟨w,g⟩ := present o (by omega)
    have f (j) := (walk hb pow s l o.2.1 o.2.2.2 v g j).hit
    have next : sample b r (U i) 2 = (expand b 0 w (h-i)).val := by
      unfold U sample
      rw [←sum,←Nat.add_mul,show 2*i+2=2*(i+1) by omega]
      exact f _
    rw [next,show U (i+1)=(expand b 0 w (h-(i+1))).val from f _,
        show h-i=h-(i+1)+1 by omega]
    exact layer hb g _

theorem Test.contract (a : Test hb r h x) (pow : 2^r=b) {U D}
    (c : Circuit hb r h D U) (z : U 0=sample b r x (2*h)) (e : U 0=U 1) :
    Test hb r 1 x := by
  have d := c.edge 0 a.2.1
  rw [←e] at d
  apply (a.transfer pow (2*h) 1).mp
  rw [←z]
  exact ⟨(c.passes 0).1,by decide,d⟩

#print axioms Test.circuit
#print axioms Test.contract
end Slow
