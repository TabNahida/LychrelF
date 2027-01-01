import CenterPositions

/-! Surround an arbitrary collection of middles by digit pairs with
specified sums. A leading 18 forces both end digits to equal nine. -/
namespace DecimalMiddle
open Coded ImagePairs DecimalAncestor DecimalObstruction
set_option maxHeartbeats 3300000
set_option maxRecDepth 7000
variable {u v w : W} {q n k : Nat} {s t : Cut} {a b : D}
variable {qs : List Nat} {ws : List W}

def tiles (q : Nat) := pairs.filter fun p => p.1.val+p.2.val==q

theorem tile (a b : D) (q : Nat) : (a,b)∈tiles q ↔ a.val+b.val=q := by
  simp [tiles,pairs_all]

def flank : List Nat → List W → List W
  | [],ms => ms
  | q::qs,ms => (tiles q).flatMap fun p => (flank qs ms).map fun w => around w p

def ways : List Nat → Nat
  | [] => 1
  | q::qs => (tiles q).length*ways qs

theorem size (qs : List Nat) (ms : List W) : (flank qs ms).length=ways qs*ms.length := by
  induction qs with
  | nil => simp [flank,ways]
  | cons q qs ih =>
    rw [flank,ways,Nat.mul_assoc,←ih]
    generalize tiles q = ps
    induction ps with
    | nil => simp
    | cons p ps h =>
      rw [List.flatMap_cons,List.length_append,List.length_map,h,List.length_cons,Nat.succ_mul,
        Nat.add_comm]

theorem distinct (qs : List Nat) (nd : ws.Nodup) : (flank qs ws).Nodup := by
  induction qs with
  | nil => exact nd
  | cons q qs ih =>
    rw [flank]
    apply List.pairwise_flatMap.mpr
    constructor
    · intro p _
      refine List.Pairwise.map _ ?_ ih
      intro a b ne eq
      exact ne (unwrap eq).2.2
    · have h : (tiles q).Nodup := List.Pairwise.filter _ pairs_once
      refine List.Pairwise.imp ?_ h
      intro u v ne x hx y hy eq
      obtain ⟨a,_,l⟩ := List.mem_map.mp hx
      obtain ⟨b,_,r⟩ := List.mem_map.mp hy
      obtain ⟨p,t,_⟩ := unwrap (l.trans (eq.trans r.symm))
      exact ne (Prod.ext p t)

theorem member : w∈flank (q::qs) ws ↔
    ∃ a b : D, ∃ v∈flank qs ws, a.val+b.val=q ∧ w=wrap a v b := by
  rw [flank,List.mem_flatMap]
  constructor
  · rintro ⟨⟨a,b⟩,h,u⟩
    obtain ⟨v,g,rfl⟩ := List.mem_map.mp u
    exact ⟨a,b,v,g,(tile _ _ _).mp h,rfl⟩
  · rintro ⟨a,b,v,h,g,rfl⟩
    exact ⟨(a,b),(tile _ _ _).mpr g,List.mem_map.mpr ⟨v,h,rfl⟩⟩

theorem nines (h : w∈flank (18::qs) ws) : ∃ v∈flank qs ws, w=wrap 9 v 9 := by
  obtain ⟨a,b,v,m,d,rfl⟩ := member.mp h
  have e : a=9 := Fin.ext (by change a.val=9;omega)
  have f : b=9 := Fin.ext (by change b.val=9;omega)
  exact ⟨v,m,by rw [e,f]⟩

theorem leading (h : w∈flank (18::qs) ws) : 0<lead w := by
  obtain ⟨_,_,rfl⟩ := nines h
  exact (by decide : 0<(9:D).val)

theorem width (h : w∈flank qs ws) (len : ∀ v∈ws, v.length=n) :
    w.length=2*qs.length+n := by
  induction qs generalizing w with
  | nil => simpa using len w h
  | cons q qs ih =>
    obtain ⟨a,b,v,m,_,rfl⟩ := member.mp h
    have := ih m
    simp [wrap]
    omega

theorem sum_eq (h : u∈flank qs [v]) (g : w∈flank qs [v]) : mirrorSum u=mirrorSum w := by
  induction qs generalizing u w with
  | nil => simp [flank] at h g;rw [h,g]
  | cons q qs ih =>
    obtain ⟨a,b,x,m,d,rfl⟩ := member.mp h
    obtain ⟨c,e,y,p,r,rfl⟩ := member.mp g
    have len : x.length=y.length := (width m (n:=v.length) (by simp)).trans
      (width p (n:=v.length) (by simp)).symm
    rw [ImagePairs.sum,ImagePairs.sum,d,r,len,ih m p]

theorem common_image (h : u∈flank (18::qs) [v]) (g : w∈flank (18::qs) [v]) :
    value u+Ordinary.rev 10 (value u)=value w+Ordinary.rev 10 (value w) := by
  rw [←repSum,←repSum,canonical (leading h),canonical (leading g),sum_eq h g]

theorem parent (h : w∈flank (18::qs) ws) : state w .a=true ↔
    ∃ x, 0<x ∧ x+Ordinary.rev 10 x=value w := by
  have p := leading h
  obtain ⟨v,_,rfl⟩ := nines h
  rw [state,scan_ok _ _ (Nat.le_refl _)]
  constructor
  · intro e
    obtain ⟨t,r,k,l⟩ := peelStep e
    obtain ⟨z,_,d,b⟩ := buildStep (x:=9) (y:=9) k l
    have rpos : 0<r := by
      have := t.bits
      have nine : (9:D).val=9 := rfl
      unfold Column at k
      omega
    exact ⟨value z,positiveValue (b rpos),by
      rw [←repSum,canonical (b rpos)]
      simpa [Cut.lo,Cut.hi] using d⟩
  · rintro ⟨x,u,e⟩
    rcases paths x (by omega) with k|⟨z,k,_⟩
    · rw [e,canonical p] at k
      exact k
    · rw [e,canonical p] at k
      have ne : (9:D)≠1 := by decide
      exact (ne (List.cons.inj k).1).elim

#print axioms parent
end DecimalMiddle
