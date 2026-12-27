import FifthRoute

/-! Tight gaps with outer sums 2 and 1 force the third sum to be 2b−7. -/
namespace MersenneRate
open EndpointGrowth hiding credit
open FourPair DyadicGap
set_option maxHeartbeats 2000000
variable {b r t m n g k x y a h u v j f d l i : Nat} {c e p q z : Port} {X Y Z W : Frame}

/-- A fixed outer profile gives a width-independent third-pair window. -/
def Span (b r : Nat) (X Y : Frame) :=
  ∃ p, Body b (r+2) X Y p ∧
    p.f=0 ∧ p.a+2=2^(r+2) ∧ p.j=1 ∧ p.i=0 ∧ p.z+1=b

theorem Edge.span {R : Frame} (w : Edge b r X Y) (band : Band b r)
    (a : Edge b r R X) (d : Edge b r Y Z) (xs : Standard X) (ys : Standard Y) :
    Span b r X Y := by
  obtain ⟨_,_,t,p,B,T,f,_,hi,_⟩ := w.toTwo band a d ys.1
  have te : t=r+2 := by have := xs.1;unfold Pace at T;omega
  subst t
  obtain ⟨a,j,i,z,_⟩ := hi ys.2
  exact ⟨p,B,f,a,j,i,z⟩

def Inner (b r x y : Nat) (p : Port) :=
  p.a<2^(r+2) ∧ p.f+2=2^(r+2) ∧ p.i≤1 ∧
  ∃ u, u<b ∧ u+(2*b-x)*2^(r+2)=4*b+p.a ∧
    (u+1=b ∧ p.j=1 ∧ y+1=b ∨
     u+1<b ∧ p.j=0 ∧ y=b+u ∧ p.z=u+p.i)

theorem Pair.third (w : Pair b (r+2) x y c p)
    (_hb : 31≤b) (vx : x+1<2*b)
    (cf : c.f=0) (ca : c.a+2=2^(r+2)) (cj : c.j=1)
    (ci : c.i=0) (cz : c.z+1=b) : Inner b r x y p := by
  have size := w.bounds
  obtain ⟨u,L,G,E,H⟩ := w
  have := G.bits
  have final : u<b := by unfold Gate Out at G;omega
  rw [cf] at L
  obtain ⟨v,a,f,h,d,k,l,j,m,V,D,eq⟩ := L.last
  have := D.bits
  rw [Nat.pow_succ _ (r+1)] at ca size
  have hi : a+1=2^(r+1) := by omega
  have lo : f=0 := by omega
  have K : k=0 := by omega
  have low : l=0 := by omega
  have M : m=0 := by have := D.1;unfold Gate Out at this;omega
  subst k l m
  simp only [Cell,Nat.mul_zero] at D
  rcases (V.top hi lo vx).2 with near|⟨d',product⟩
  · omega
  unfold Inner
  rw [Nat.pow_succ _ (r+1),←Nat.mul_assoc]
  rw [ci,Nat.mul_zero] at H
  rcases (show p.j=0 ∨ p.j=1 by omega) with bit|bit <;>
    simp only [Gate,Out,bit,Nat.mul_zero,Nat.mul_one] at E G <;>
    exact ⟨by omega,by omega,by omega,u,by omega⟩

theorem Inner.window (w : Inner b r x y p) (band : Band b r) :
    x+6≤2*b ∧ 2*b≤x+8 := by
  obtain ⟨h,_,_,u,v,E,_⟩ := w
  have high : 2*b-x≤5 → (2*b-x)*2^(r+2)≤5*2^(r+2) := Nat.mul_le_mul_right _
  have low : 9≤2*b-x → 9*2^(r+2)≤(2*b-x)*2^(r+2) := Nat.mul_le_mul_right _
  rw [Nat.pow_add] at h E high low
  have := band.exactB
  have := band.size
  omega

theorem Inner.next (w : Inner b r x y p) (band : Band b r)
    (wy : y+6≤2*b ∧ 2*b≤y+8) :
    x+7=2*b ∧ (y+7=2*b →
      p.f+2=2^(r+2) ∧ p.a+4=2^(r+2) ∧ p.j=0 ∧ p.z+7=b+p.i) := by
  have range := w.window band
  obtain ⟨h,_,_,u,v,E,F⟩ := w
  have high : 2*b-x≤6 → (2*b-x)*2^(r+2)≤6*2^(r+2) := Nat.mul_le_mul_right _
  have low : 8≤2*b-x → 8*2^(r+2)≤(2*b-x)*2^(r+2) := Nat.mul_le_mul_right _
  have := band.exactB
  have := band.size
  have x7 : 2*b-x=7 := by
    rw [Nat.pow_add] at h E high low
    omega
  rw [x7,Nat.pow_add] at E
  refine ⟨by omega,fun hy => ⟨by assumption,?_,by omega,by omega⟩⟩
  rw [Nat.pow_add]
  omega

theorem Span.inner (s : Span b r X Y) (band : Band b r) (vx : X.u+1<2*b) :
    ∃ q e z, Inner b r X.u Y.u q ∧ Pair b (r+2) X.v Y.v q e ∧
      Pair b (r+2) X.w Y.w e z := by
  obtain ⟨p,⟨q,e,z,P,Q,R⟩,f,a,j,i,u⟩ := s
  exact ⟨q,e,z,P.third band.size.2 vx f a j i u,Q,R⟩

def Column (b r : Nat) (X Y : Frame) :=
  ∃ q e z, Pair b (r+2) X.v Y.v q e ∧ Pair b (r+2) X.w Y.w e z ∧
    q.f+2=2^(r+2) ∧ q.a+4=2^(r+2) ∧ q.j=0 ∧ q.z+7=b+q.i

theorem Span.column (s : Span b r X Y) (band : Band b r)
    (t : Span b r Y Z) (u : Span b r Z W)
    (vx : X.u+1<2*b) (vy : Y.u+1<2*b) (vz : Z.u+1<2*b) : Column b r X Y := by
  obtain ⟨q,e,z,A,B,C⟩ := s.inner band vx
  obtain ⟨_,_,_,D,_⟩ := t.inner band vy
  obtain ⟨_,_,_,F,_⟩ := u.inner band vz
  have y := (D.next band (F.window band)).1
  exact ⟨q,e,z,B,C,(A.next band (D.window band)).2 y⟩
end MersenneRate
