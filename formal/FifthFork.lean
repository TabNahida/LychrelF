import FifthHead

/-! Three possible exterior sums and the carry word immediately inside them. -/
namespace MersenneRate
open EndpointGrowth hiding credit
open FourPair DyadicGap
set_option maxHeartbeats 2000000
variable {b r t m n g k x y a h u v j f d l i : Nat} {c e p q z : Port} {X Y Z W : Frame}

def Finishes (b s u y : Nat) (p : Port) : Prop :=
  u+1<2*b ∧ p.i≤1 ∧
  ((u+1<b ∧ y=u+s ∧ p.j=0 ∧ p.z=u+p.i) ∨
   (u+1=b ∧ y+1=s+p.i ∧ p.j=1 ∧
      ((p.i=0 ∧ p.z+1=b) ∨ (p.i=1 ∧ p.z=0))) ∨
   (b≤u ∧ y+b=u+s+1 ∧ p.j=1 ∧ p.z+b=u+p.i))

theorem finish (w : Gate b u c.i c.j p.i p.j)
    (eq : y+b*p.j=c.z+u+c.j) (ez : p.z+b*c.i=u+p.i)
    (js : c.j=1) (ze : c.z+1=g+c.i) :
    Finishes b g u y p := by
  have := w.bits
  unfold Finishes
  rcases (show c.i=0 ∨ c.i=1 by omega) with a|a <;>
    rcases (show p.j=0 ∨ p.j=1 by omega) with d|d <;>
    simp only [a,d,Gate,Out,Nat.mul_zero,Nat.mul_one] at w eq ez <;> omega

def Turn (b t s x y : Nat) (p : Port) : Prop :=
  p.a<2^t ∧ ∃ u, Finishes b s u y p ∧
    ((s=2 ∧ p.f=0 ∧ u=x*2^t+p.a) ∨
     (s=3 ∧ ((p.f=0 ∧ u+1=b ∧ u+b=x*2^t+p.a) ∨
             (p.f=1 ∧ u+2*b=x*2^t+p.a))))

theorem Pair.turn (w : Pair b t x y c p)
    (small : 2≤g ∧ g≤3) (len : 1≤t)
    (j : c.j=1) (z : c.z+1=g+c.i) (low : c.f=0) (a : c.a+2=g) :
    Turn b t g x y p := by
  refine ⟨w.bounds.2.2.1,?_⟩
  obtain ⟨u,L,G,E,H⟩ := w
  refine ⟨u, finish G E H j z,?_⟩
  rw [low] at L
  rcases (show c.a=0 ∨ c.a=1 by omega) with e|e
  · rw [e] at L
    exact .inl ⟨by omega,zeroWord L⟩
  · rw [e] at L
    cases t with
    | zero => omega
    | succ t => exact .inr ⟨by omega,oneWord L⟩

def Pace (r s t : Nat) : Prop := (s=1 ∧ t=r+3) ∨ (s=2 ∧ t=r+2)

def Shape (b r t : Nat) (X Y : Frame) (p : Port) : Prop :=
  (Y.s=1 ∧ ((X.s=1 ∧ t=r+2) ∨ (X.s=3 ∧ t=r+1)) ∧
    X.q+1=b ∧ Drop b t Y.q p) ∨
  (Pace r X.s t ∧ Turn b t Y.s X.q Y.q p)

def Body (b t : Nat) (X Y : Frame) (p : Port) : Prop :=
  ∃ q e z, Pair b t X.u Y.u p q ∧ Pair b t X.v Y.v q e ∧ Pair b t X.w Y.w e z

theorem Edge.shape (w : Edge b r X Y) (band : Band b r) :
    ∃ t p, Shape b r t X Y p ∧ Body b t X Y p := by
  obtain ⟨_,_,cap,hs⟩ := w.start
  have bnd := w.stop.2.2.2
  obtain ⟨t,c,⟨p,q,e,z,g,L,M,N⟩,low,j,ez,d⟩ := w.first band
  have := band.rank
  refine ⟨t,p,?_,q,e,z,L,M,N⟩
  rcases d with ⟨ys,a,T⟩|⟨ys,a,T⟩
  · exact .inl ⟨ys,T,g.top band.size.2 (by omega) low a (by omega) j (by omega)⟩
  · exact .inr ⟨T,g.turn (by omega) (by omega) j ez low a⟩

theorem Turn.low (w : Turn b t g x y p) (band : Band b r)
    (pace : Pace r n t) :
    (g=2 ∨ g=3) ∧ (n=1 → x≤3) ∧ x≤7 ∧ 0<y ∧
      (g=2 → (n=1 → x≤1) ∧ x≤3) := by
  obtain ⟨f,u,F,A⟩ := w
  unfold Finishes at F
  have total := band.exactB
  have size := band.size
  have M : (n=1 ∧ 2^t=b+1) ∨ (n=2 ∧ 2*2^t=b+1) := by
    rcases pace with ⟨h,rfl⟩|⟨h,rfl⟩ <;> rw [Nat.pow_add] <;> omega
  have bound : (2≤x → 2*2^t≤x*2^t) ∧ (4≤x → 4*2^t≤x*2^t) ∧
      (8≤x → 8*2^t≤x*2^t) :=
    ⟨fun h => Nat.mul_le_mul_right _ h,fun h => Nat.mul_le_mul_right _ h,
      fun h => Nat.mul_le_mul_right _ h⟩
  omega

theorem Edge.cap (w : Edge b r X Y) (band : Band b r) :
    (X.s=3 → X.q+1=b) ∧ (X.s=2 → X.q≤7) ∧ (Y.s=1 → Y.q≤1) ∧
    (Y.s=2 → 0<Y.q ∧ X.s≤2 ∧ (X.s=1 → X.q≤1) ∧ X.q≤3) ∧
    (Y.s=3 → X.s≤2 ∧ (X.s=1 → X.q≤3)) := by
  obtain ⟨t,p,S,_⟩ := w.shape band
  rcases S with ⟨_,_,_,D⟩|⟨pace,T⟩
  · unfold Drop at D
    omega
  · have := T.low band pace
    unfold Pace at pace
    omega
end MersenneRate
