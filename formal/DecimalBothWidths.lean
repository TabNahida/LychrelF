import DecimalJointGrowth

/-!
When a common target has parents of both widths, the larger
parents start in 1 and end in 0, while the smaller ones have
outer digit sum 11. If both themselves have parents, the widths
of these earlier inputs are therefore forced.
-/
namespace DecimalAncestor.Rise
open Coded ImagePairs
set_option maxHeartbeats 1200000

theorem mirrorBound (w : W) : mirrorSum w < 2*10^w.length := by
  have h := EndpointGrowth.word_bound (by decide : 1<10) w
  have j := EndpointGrowth.word_bound (by decide : 1<10) w.reverse
  rw [List.length_reverse] at j
  unfold mirrorSum
  omega

theorem starts {u : W} (p : Real .c 1 u) : lead u=1 := by
  obtain ⟨v,rfl,_⟩ := tail p
  rfl

theorem lastZero {w : W} {x : D} (r : Reached (wrap x w 0)) :
    False := by
  obtain ⟨u,pos,len,eq⟩ := r
  obtain ⟨a,b,v,rfl,l⟩ := peel (n:=w.length) (w:=u) (by rw [len];simp [wrap])
  change 0<a.val at pos
  rw [ImagePairs.sum,wrapped] at eq
  simp only [layer] at eq
  change a.val+b.val+10*((a.val+b.val)*10^v.length+mirrorSum v)=10*(x.val*10^w.length+value w)+0 at eq
  have nine : a.val+b.val=10 := by omega
  rw [nine,l] at eq
  have wh := EndpointGrowth.word_bound (by decide : 1<10) w
  have big := Nat.mul_le_mul_right (10^w.length) x.isLt
  rw [Nat.succ_mul] at big
  omega

theorem mixed {n : Nat} {u v : W} (a : 0<lead u) (b : 0<lead v)
    (l : u.length=n+1) (m : v.length=n)
    (eq : mirrorSum u=mirrorSum v) (pu : Parent u) (pv : Parent v) :
    2≤n ∧ Real .c 1 u ∧ Reached v := by
  cases n with
  | zero =>
    have := List.length_eq_zero_iff.mp m
    subst v
    simp [lead] at b
  | succ k =>
    obtain ⟨x,y,w,rfl,wl⟩ := peel (n:=k) l
    change 0<x.val at a
    have sm := mirrorBound v
    rw [m,Nat.pow_succ] at sm
    rw [ImagePairs.sum,wl] at eq
    unfold layer at eq
    have two : x.val+y.val < 2 := by
      apply Classical.byContradiction
      intro no
      have t := Nat.mul_le_mul_right (10^k) (show 2 ≤ x.val+y.val by omega)
      omega
    have end' : y=0 := Fin.ext (show y.val=0 by omega)
    have sum : x.val+y.val=1 := by omega
    rw [sum,Nat.one_mul] at eq
    have r : Real .c 1 (wrap x w y) := by
      rcases pu with p|p
      · subst y;exact (lastZero p).elim
      · exact p
    cases k with
    | zero =>
      obtain ⟨d,rfl⟩ := List.length_eq_one_iff.mp m
      have e : mirrorSum [d]=d.val+d.val := by simp [mirrorSum,one]
      rw [e] at eq
      omega
    | succ i =>
      refine ⟨by omega,r,?_⟩
      obtain ⟨c,d,h,rfl,j⟩ := peel (n:=i) m
      change 0<c.val at b
      rw [ImagePairs.sum,j,Nat.pow_succ,layer] at eq
      have small := mirrorBound h
      rw [j] at small
      have must : c.val+d.val=11 := by
        have opt : c.val+d.val=1 ∨ c.val+d.val=11 := by omega
        rcases opt with one|eleven
        · rw [one,Nat.one_mul] at eq;omega
        · exact eleven
      rcases pv with p|p
      · exact p
      · have t : c.val=1 := starts p
        omega

#print axioms mixed
end DecimalAncestor.Rise
