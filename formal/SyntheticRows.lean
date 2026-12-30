import SignalPulse
import DecimalProject

namespace DecimalSynthetic
open Lean.Grind
open DecimalSignal (A B C H D N K Bez block)
attribute [local instance 100] Semiring.natCast Ring.intCast
set_option maxHeartbeats 2400000
variable {R : Type} [CommRing R]
variable {x y z u a b c h s t : R} {f g : Nat → R} {w : List Int}

def P (z : R) := (A:R)-(B:R)*z

def tail (f : Nat → R) (j : Nat) := f (j+1)

/-- Unnormalized projection of the inhomogeneous terms. -/
def weight : List Int → (Nat → R) → R
  | [],_ => 0
  | d::v,f => (H v:R)*f 0+(d:R)*weight v (tail f)

def Lin : List Int → (Nat → R) → R → R → Prop
  | [],_,p,q => p=q
  | d::v,f,p,q => ∃ r, ((d:R)+1)*p-(d:R)*r=f 0 ∧ Lin v (tail f) r q

/-- Membership in the image of the 53-row Laurent matrix at z. -/
def Image (z : R) (f : Nat → R) := ∃ a, Lin block f a (z*a)

theorem Lin.add (p : Lin w f a b) (q : Lin w g x y) (s t : R) :
    Lin w (fun i => s*f i+t*g i) (s*a+t*x) (s*b+t*y) := by
  induction w generalizing f g a x with
  | nil =>
    change a=b at p
    change x=y at q
    rw [p,q];rfl
  | cons d w ih =>
    obtain ⟨u,c,v⟩ := p
    obtain ⟨r,e,l⟩ := q
    exact ⟨s*u+t*r,by grind,ih v l⟩

theorem Lin.changed {g : Nat → R} (p : Lin w f a b)
    (h : ∀ j, j<w.length → f j=g j) : Lin w g a b := by
  induction w generalizing f g a with
  | nil => exact p
  | cons d w ih =>
    obtain ⟨u,e,p⟩ := p
    exact ⟨u,e.trans (h _ (by simp)),ih p fun j l => h (j+1) (by simpa using l)⟩

theorem Lin.ends (p : Lin w f a b) : (H w:R)*a-(D w:R)*b=weight w f := by
  induction w generalizing f a with
  | nil =>
    change a=b at p
    rw [p,H,D,weight];grind
  | cons d w ih =>
    obtain ⟨u,e,p⟩ := p
    have y := ih p
    rw [H,D,weight]
    grind

theorem combine (p : Image z f) (q : Image z g)
    {v : Nat → R} (s t : R) (e : ∀ i, s*f i+t*g i=v i) : Image z v := by
  obtain ⟨a,p⟩ := p
  obtain ⟨b,q⟩ := q
  have h := p.add q s t
  rw [show s*(z*a)+t*(z*b)=z*(s*a+t*b) by grind] at h
  exact ⟨_,h.changed (fun i _ => e i)⟩

theorem scale (p : Image z f) (s : R) : Image z (fun i => s*f i) :=
  combine p p s 0 (fun i => by grind)

/-- Division-free adjugate identity, including arbitrary endpoints.
It works over rings with zero divisors. -/
theorem solve (w : List Int) (f : Nat → R) (s t h : R) :
    Lin w (fun i => (s*(H w:R)-t*(D w:R))*f i)
      (s*weight w f+(D w:R)*h) (t*weight w f+(H w:R)*h) := by
  induction w generalizing f s t h with
  | nil => rw [Lin,weight,H,D];grind
  | cons d w ih =>
    have p := ih (tail f) (((d:R)+1)*s) ((d:R)*t) (((d:R)+1)*h+t*f 0)
    rw [H,D,weight,Lin]
    refine ⟨((d:R)+1)*s*weight w (tail f)+(D w:R)*(((d:R)+1)*h+t*f 0),?_,?_⟩
    · grind
    · rw [show t*((H w:R)*f 0+(d:R)*weight w (tail f))+
            ((↑((d+1)*H w):R))*h =
          (d:R)*t*weight w (tail f)+(H w:R)*(((d:R)+1)*h+t*f 0) by grind]
      apply p.changed
      intro j _
      unfold tail
      grind

theorem blockH : (H block:R)=(C:R)*(A:R) := by
  rw [DecimalSignal.block_H,Ring.intCast_mul]

theorem blockD : (D block:R)=(C:R)*(B:R) := by
  rw [DecimalSignal.block_D,Ring.intCast_mul]

theorem determinant (z : R) : (H block:R)-z*(D block:R)=(C:R)*P z := by
  rw [blockH,blockD,P];grind

theorem annihilate (z : R) (f : Nat → R) :
    Image z (fun j => ((C:R)*P z)*f j) := by
  have h := solve block f 1 z 0
  rw [Semiring.one_mul,determinant,Semiring.one_mul] at h
  refine ⟨weight block f,?_⟩
  simpa only [Semiring.mul_zero,Semiring.add_zero] using h

def Multiple (p x : R) := ∃ y, x=p*y

theorem needed (g : Image z f) : Multiple (P z) (weight block f) := by
  obtain ⟨u,p⟩ := g
  have h := p.ends
  rw [blockH,blockD] at h
  exact ⟨(C:R)*u,by rw [P,←h];grind⟩

end DecimalSynthetic
