import SyntheticRows

namespace DecimalSynthetic
open Lean.Grind
open DecimalSignal (A B C H D N K Bez block)
attribute [local instance 100] Semiring.natCast Ring.intCast
set_option maxHeartbeats 2400000
variable {R : Type} [CommRing R]
variable {x y z u a b c h s t : R} {f g : Nat → R} {w : List Int}

def Coprime (a b : R) := ∃ s t, a*s+b*t=1

theorem Coprime.times (p : Coprime a c) (q : Coprime b c) : Coprime (a*b) c := by
  obtain ⟨s,t,e⟩ := p
  obtain ⟨u,v,d⟩ := q
  exact ⟨s*u,t+a*s*v,by grind⟩

theorem Coprime.of_factor {x : Int} (p : Coprime (Int.cast x) z) {y : Int} (h : y∣x) :
    Coprime (Int.cast y) z := by
  obtain ⟨r,e⟩ := h
  obtain ⟨s,t,u⟩ := p
  rw [e,Ring.intCast_mul] at u
  exact ⟨(r:R)*s,t,by grind⟩

theorem integer_units : Coprime (A:R) (B:R) := by
  obtain ⟨u,v,e⟩ := DecimalSignal.base
  refine ⟨(u:R),(v:R),?_⟩
  have t := congrArg (Int.cast : Int → R) e
  rwa [Ring.intCast_add,Ring.intCast_mul,Ring.intCast_mul,Ring.intCast_one] at t

theorem units (inv : z*u=1) : Coprime (A:R) (P z) ∧ Coprime (B:R) (P z) := by
  obtain ⟨x,y,e⟩ := integer_units (R:=R)
  unfold P
  exact ⟨⟨x+u*y,-u*y,by grind⟩,⟨z*x+y,x,by grind⟩⟩

theorem split (inv : z*u=1) : Coprime (C:R) (P z) := by
  have l := (units inv).1
  have y := l.times l
  rw [←Ring.intCast_mul] at y
  exact y.of_factor (by decide : C∣A*A)

theorem cancel (p : Coprime a c) (e : Multiple c (a*b)) : Multiple c b := by
  obtain ⟨x,y,f⟩ := p
  obtain ⟨u,g⟩ := e
  exact ⟨u*x+y*b,by grind⟩

/-- Split a class represented by f into one killed by C and one killed
by P. Both parts are represented by scalar multiples of f. -/
theorem decomposition (inv : z*u=1) (f : Nat → R) :
    ∃ f₂ fₚ : Nat → R, (∀ i, f i=f₂ i+fₚ i) ∧
    Image z (fun i => (C:R)*f₂ i) ∧ Image z (fun i => P z*fₚ i) := by
  obtain ⟨s,t,g⟩ := split inv
  have e := annihilate z f
  refine ⟨fun i => P z*t*f i,fun i => (C:R)*s*f i,fun i => by grind,?_,?_⟩
  · exact combine e e t 0 (fun i => by grind)
  exact combine e e s 0 (fun i => by grind)

theorem no_overlap (inv : z*u=1)
    (a : Image z (fun i => (C:R)*f i)) (b : Image z (fun i => P z*f i)) :
    Image z f := by
  obtain ⟨s,t,g⟩ := split inv
  exact combine a b s t (fun i => by grind)

theorem twice (e : Multiple (P z) (weight block f)) :
    Image z (fun i => (C:R)*(C:R)*f i) := by
  obtain ⟨q,w⟩ := e
  obtain ⟨s,t,l⟩ := integer_units (R:=R)
  let r := (z*s+t)*q
  have step := solve block f ((C:R)*s) (-(C:R)*t) r
  rw [blockH,blockD] at step
  have size : (C:R)*s*((C:R)*(A:R))- -(C:R)*t*((C:R)*(B:R))=(C:R)*(C:R) := by
    grind
  have close : -(C:R)*t*weight block f+(C:R)*(A:R)*r =
      z*((C:R)*s*weight block f+(C:R)*(B:R)*r) := by
    rw [w,P]
    unfold r
    grind
  rw [size,close] at step
  exact ⟨_,step⟩

def Primitive (z : R) (f : Nat → R) := Image z (fun i => P z*f i)

/-- On the P-part, one scalar congruence is necessary and sufficient,
with integral coefficients, even before applying a realization. -/
theorem classifier (inv : z*u=1) (h : Primitive z f) :
    Image z f ↔ Multiple (P z) (weight block f) := by
  refine ⟨needed,fun p => ?_⟩
  obtain ⟨s,t,e⟩ := (split inv).times (split inv)
  exact combine (twice p) h s t (fun i => by grind)

end DecimalSynthetic
