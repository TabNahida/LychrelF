import MiddleRoots

/-! No width restriction on the positive parents of a complete
even profile starting at 18. The entire fibre is recovered. -/
namespace DecimalMiddle
open Coded ImagePairs DecimalAncestor DecimalObstruction
set_option maxHeartbeats 3300000
set_option maxRecDepth 7000
variable {u v w : W} {q n k : Nat} {s t : Cut} {a b : D}
variable {qs : List Nat} {ws : List W}

theorem mirror_bound (w : W) : mirrorSum w<2*10^w.length := by
  have small := EndpointGrowth.word_bound (by decide : 1<10) w
  have t := EndpointGrowth.word_bound (by decide : 1<10) w.reverse
  rw [List.length_reverse] at t
  unfold mirrorSum
  omega

theorem same_width (h : u∈flank (18::qs) ws) (e : mirrorSum u=mirrorSum w) :
    w.length=u.length := by
  obtain ⟨v,_,rfl⟩ := nines h
  have upper := mirror_bound (wrap 9 v 9)
  have len : (wrap (9:D) v 9).length=v.length+2 := by simp [wrap]
  rw [ImagePairs.sum,show (9:D).val+(9:D).val=18 from rfl] at e
  rw [len] at upper ⊢
  have small := mirror_bound w
  by_cases lt : w.length<v.length+2
  · have l := Nat.pow_le_pow_right (n:=10) (by decide) (show w.length≤v.length+1 by omega)
    rw [Nat.pow_succ] at l
    unfold layer at e
    omega
  by_cases gt : v.length+2<w.length
  · obtain ⟨a,b,t,g,k⟩ := peel (n:=w.length-2) (w:=w) (by omega)
    have big : v.length+1≤t.length := by omega
    have l := Nat.pow_le_pow_right (n:=10) (by decide) big
    rw [Nat.pow_succ] at l
    rw [ImagePairs.sum,show (9:D).val+(9:D).val=18 from rfl,Nat.pow_add] at upper
    rw [g,ImagePairs.sum] at e
    unfold layer at upper e
    have bound : 8≤a.val+b.val := by omega
    have := Nat.mul_le_mul_right (10^t.length) bound
    have pos : 0<10^v.length := Nat.pow_pos (by decide)
    omega
  omega

theorem same_shells (h : u∈flank qs [[]]) (len : w.length=u.length)
    (e : mirrorSum u=mirrorSum w) : w∈flank qs [[]] := by
  induction qs generalizing u w with
  | nil =>
    simp [flank] at h
    simp [flank,h] at len ⊢
    exact len
  | cons q qs ih =>
    obtain ⟨a,b,v,inside,g,rfl⟩ := member.mp h
    obtain ⟨c,d,t,rfl,k⟩ := peel (n:=v.length) (w:=w) (by rw [len];simp [wrap])
    rw [ImagePairs.sum,ImagePairs.sum,k] at e
    obtain ⟨z,tv⟩ := ImagePairs.unique (by decide : 1<10) _ rfl k e
    exact member.mpr ⟨c,d,t,ih inside k tv,z.symm.trans g,rfl⟩

theorem fibre (h : u∈flank (18::qs) [[]]) (x : Nat) :
    x∈(flank (18::qs) [[]]).map value ↔
    0<x ∧ x+Ordinary.rev 10 x=value u+Ordinary.rev 10 (value u) := by
  constructor
  · intro m
    obtain ⟨w,p,rfl⟩ := List.mem_map.mp m
    exact ⟨positiveValue (leading p),common_image p h⟩
  · rintro ⟨_,e⟩
    rw [←repSum,←repSum,canonical (leading h)] at e
    exact List.mem_map.mpr ⟨rep x,same_shells h (same_width h e.symm) e.symm,valRep x⟩

theorem root_fibre (h : u∈flank (18::qs) [[]]) (x : Nat) :
    x∈(roots (18::qs) [[]]).map value ↔
    0<x ∧ x+Ordinary.rev 10 x=value u+Ordinary.rev 10 (value u) ∧ NoParent x := by
  have e := root_exact qs (ws:=[[]]) (by simp)
  constructor
  · intro m
    obtain ⟨w,p,rfl⟩ := List.mem_map.mp m
    obtain ⟨g,r⟩ := (e.2 _).mp p
    exact ⟨positiveValue (leading g),common_image g h,r⟩
  · rintro ⟨p,g,r⟩
    obtain ⟨w,m,rfl⟩ := List.mem_map.mp ((fibre h x).mpr ⟨p,g⟩)
    exact List.mem_map.mpr ⟨w,(e.2 _).mpr ⟨m,r⟩,rfl⟩

#print axioms fibre
#print axioms root_fibre
end DecimalMiddle
