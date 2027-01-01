import CenterCut

/-! Two outer pairs suffice to reach any inner state from
either possible high carry, including the leading-digit constraint. -/
namespace DecimalObstruction
open Coded ImagePairs DecimalAncestor
set_option maxHeartbeats 2300000
variable {u v w l r : W} {x y z b n : Nat} {s t : Cut} {a c : D}

def side (s : Cut) : D := ⟨1+s.hi,by have := s.bits; omega⟩

theorem bridge (outer : s.lo=0) (inside : Arrives t v) :
    ∃ a b d e : D, 0<a.val ∧ ∃ z : W, 0<lead z ∧
      z.length=(wrap a (wrap b v d) e).length ∧
      mirrorSum z=s.hi*10^z.length+value (wrap a (wrap b v d) e) := by
  obtain ⟨u,h,l⟩ := make t.bits.2 s.bits.1
  have inner : Column u t (10*t.lo+1) (side t).val (side s).val := by
    have := t.bits
    unfold Column side
    dsimp only
    omega
  have rim : Column s u (10*s.hi+1) (side u).val (1:D).val := by
    have := s.bits
    have one : (1:D).val=1 := rfl
    unfold Column side
    dsimp only
    omega
  obtain ⟨w,len,eq,_⟩ := buildStep inner inside
  have ok : Arrives u (wrap (side t) v (side s)) := ⟨w,len,eq⟩
  obtain ⟨z,sz,rule,pos⟩ := buildStep (x:=side u) (y:=1) rim ok
  rw [outer,Nat.add_zero,←sz] at rule
  exact ⟨side u,side t,side s,1,by change 0<1+u.hi;omega,z,pos (by omega),sz,rule⟩

theorem append_digit (a : D) (h : Supports v) : ∃ b : D, Supports (wrap a v b) := by
  obtain ⟨t,inside⟩ := h
  let j := a.val+10-(9*t.lo+t.hi)
  have z := t.bits
  have j₁ : j<20 := by unfold j; omega
  let b : D := ⟨j%10,by omega⟩
  obtain ⟨s,hi,lo⟩ := make (a:=1-j/10) (by omega) t.bits.2
  have rule : Column s t (9*t.lo+b.val) a.val b.val := by
    unfold Column
    unfold b j at *
    dsimp only
    omega
  obtain ⟨w,len,eq,_⟩ := buildStep (x:=a) (y:=b) rule inside
  exact ⟨b,s,w,len,eq⟩

def Within (v : W) (k : Nat) :=
  ∃ x, 0<x ∧ Completion v (x+Ordinary.rev 10 x) ∧
    (rep (x+Ordinary.rev 10 x)).length≤v.length+2*k

theorem realized (arr : Supports v) : Within v 2 := by
  obtain ⟨t,h⟩ := arr
  obtain ⟨a,b,d,e,p,z,l,len,eq⟩ := bridge (s:=.a) rfl h
  have g : 0<lead (wrap a (wrap b v d) e) := p
  have sum : value z+Ordinary.rev 10 (value z)=value (wrap a (wrap b v d) e) := by
    rw [←repSum,canonical l,eq]
    simp [Cut.hi]
  refine ⟨value z,positiveValue l,?_⟩
  rw [sum]
  exact ⟨⟨positiveValue g,[a,b],[d,e],rfl,by rw [canonical g];simp [wrap]⟩,
    by rw [canonical g];simp [wrap]⟩

theorem shifted_lift (arr : Supports v) (c : D) : Within (c::v) 3 := by
  obtain ⟨f,t,h⟩ := append_digit c arr
  obtain ⟨a,b,d,e,p,z,l,len,eq⟩ := bridge (s:=.c) rfl h
  let y : W := 1::wrap a (wrap b (wrap c v f) d) e
  have g : 0<lead y := by exact (by decide : 0<(1:D).val)
  have sum : value z+Ordinary.rev 10 (value z)=value y := by
    rw [←repSum,canonical l,eq,len]
    unfold y
    rw [val_cons]
    rfl
  refine ⟨value z,positiveValue l,?_⟩
  rw [sum]
  exact ⟨⟨positiveValue g,[1,a,b],[f,d,e],rfl,by rw [canonical g];simp [wrap,y]⟩,
    by rw [canonical g];simp [wrap,y]⟩

theorem radius (v : W) (h : Supports v ∨ Supports v.tail) : Within v 3 := by
  have widen (q : Supports v) : Within v 3 := by
    obtain ⟨x,p,g,len⟩ := realized q
    exact ⟨x,p,g,by omega⟩
  rcases h with h|h
  · exact widen h
  cases v with
  | nil => exact widen h
  | cons c v => exact shifted_lift h c

theorem both (v : W) : HasParent v ↔ Supports v ∨ Supports v.tail := by
  refine ⟨necessary,fun h => ?_⟩
  obtain ⟨x,p,c,_⟩ := radius v h
  exact ⟨x,p,c⟩

#print axioms both
end DecimalObstruction
