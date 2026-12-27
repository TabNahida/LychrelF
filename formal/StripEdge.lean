import StripEnds

/-! At the short extremum a single changed carry would make
both period totals even, just as in the obstruction one pair later.
A possible adjacent pair across the low seam needs extra care. -/
namespace Ribbon.Farey
open Overlap Window
set_option maxHeartbeats 7000000
variable {u v m i j n : Nat} {c d : Nat → Bool} {X Y : Word}

theorem mask (hu : 3≤u) (p : Period X u) (z : Zeros X i n)
    (a : (i+u-1)%u=u-1) (b : (i+n)%u=u-1) : EndMask X u := by
  have w := congrArg (fun x => (x+1)%u) a
  rw [Nat.mod_add_mod,show i+u-1+1=i+u by omega,
    Nat.add_mod_right,show u-1+1=u by omega,Nat.mod_self] at w
  have y (j : Nat) : X j=X (i+j) := by
    rw [←periodic_mod p (i+j),←Nat.mod_add_mod,w,Nat.zero_add,periodic_mod p]
  have t := z.bound (by omega) p
  have r := z.pos
  have e : n=u-1 := by
    rw [←Nat.mod_add_mod,w,Nat.zero_add] at b
    by_cases f : n=u
    · rw [f,Nat.mod_self] at b;omega
    rw [Nat.mod_eq_of_lt (by omega)] at b;omega
  refine ⟨?_,?_,?_⟩
  · rw [y,Nat.add_zero,z.start]
  · rw [y,←e,z.stop]
  intro j l k
  rw [y,z.mid _ l (by omega)]

theorem shortGap (hu : 3≤u) (hv : u+2≤v) (odd : u%2=1) (ov : v%2=1)
    (cop : Nat.Coprime u v) (px : Primitive X u) (py : Primitive Y v)
    (dx : Digits 2 X) (dy : Digits 2 Y) (h : Segment 3 X Y c d m)
    (hm : u*v+u+v≤m+3) (f : c 0=c (u*v) ∨ d 0=d (u*v)) : OddGaps X := by
  have w : Views 3 X Y (u+v-2) := views (by omega) (by omega) cop px.1 py.1 h (by omega)
  have adj := adjacent hu hv odd cop px.1 py.1 dx dy
    (px.varied (by omega)) (py.varied (by omega)) h hm ov f
  intro i g z
  by_cases a : g%2=1
  · exact a
  exfalso
  have ban := noHighRun hu hv px.1 py dx dy w odd z a
  have r : X (i+g+1)=0 := by
    by_cases b : X (i+g+1)=0
    · exact b
    exfalso
    apply ban (i+1)
    intro j hj
    by_cases e : 2*j=g
    · rw [e,show i+1+g=i+g+1 by omega];have := dx (i+g+1);omega
    rw [show i+1+2*j=i+(2*j+1) by omega]
    exact z.mid _ (by omega) (by omega)
  have l : X (i+u-1)=0 := by
    by_cases b : X (i+u-1)=0
    · exact b
    exfalso
    apply ban (i+u-1)
    intro j hj
    by_cases e : j=0
    · rw [e,Nat.mul_zero,Nat.add_zero];have := dx (i+u-1);omega
    rw [show i+u-1+2*j=i+(2*j-1)+u by omega,px.1]
    exact z.mid _ (by omega) (by omega)
  have x := adj (i+u-1) l (by rw [show i+u-1+1=i+u by omega,px.1,z.start])
  have y := adj (i+g) z.stop r
  exact excludeEnd hu x.1 odd px.1 py.1 dx dy h hm f (mask hu px.1 z x.2.1 y.2.1)

theorem both3bits (hu : 3≤u) (hv : u+2≤v) (odd : u%2=1) (ov : v%2=1)
    (cop : Nat.Coprime u v) (px : Primitive X u) (py : Primitive Y v)
    (dx : Digits 2 X) (dy : Digits 2 Y) (h : Segment 3 X Y c d m)
    (hm : u*v+u+v≤m+3) : c 0≠c (u*v) ∧ d 0≠d (u*v) := by
  have nx := px.varied (by omega)
  have ny := py.varied (by omega)
  have a : Consecutive X Y := ⟨0,fun i => by have := dx i;omega,fun i => by have := dy i;omega⟩
  have v3 : 3≤v := by omega
  have w : Views 3 X Y (u+v-2) := views (by omega) (by omega) cop px.1 py.1 h (by omega)
  suffices f : ¬(c 0=c (u*v) ∨ d 0=d (u*v)) from
    ⟨fun e => f (.inl e),fun e => f (.inr e)⟩
  intro f
  have xo := shortGap hu hv odd ov cop px py dx dy h hm f
  obtain ⟨A,p,r⟩ := decodeBits (by omega) px.1 dx nx xo
  have yo := inheritOdd hu v3 px.1 py.1 dx dy nx r ov w
  obtain ⟨B,q,s⟩ := decodeBits (by omega) py.1 dy ny yo
  have d3 : Digits 3 X := fun i => by have := dx i;omega
  have e3 : Digits 3 Y := fun i => by have := dy i;omega
  have g := openEnds (by decide) (by omega) (by omega) cop px.1 py.1 d3 e3 nx ny h (by omega)
  have t := bitTotal (by decide) h a (show u*v≤m by omega)
  have xx : total X (u*v)=2*(v*total A u) := by
    rw [Nat.mul_comm u v,total_blocks px.1,evenMass p r,Nat.mul_left_comm]
  have yy : total Y (u*v)=2*(u*total B v) := by
    rw [total_blocks py.1,evenMass q s,Nat.mul_left_comm]
  rw [xx,yy] at t
  have flip : ∀ a b : Bool, a≠b → a.toNat+b.toNat=1 := by decide
  rcases f with a|a
  · have z := flip _ _ (show d 0≠d (u*v) from fun k => g ⟨a,k⟩)
    rw [a] at t;omega
  have z := flip _ _ (show c 0≠c (u*v) from fun k => g ⟨k,a⟩)
  rw [a] at t;omega

#print axioms both3bits
end Ribbon.Farey
