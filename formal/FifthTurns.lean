import FifthFork

/-! Successive tight gaps force a short list of second sums. -/
namespace MersenneRate
open EndpointGrowth hiding credit
open FourPair DyadicGap
set_option maxHeartbeats 2000000
variable {b r t m n g k x y a h u v j f d l i : Nat} {c e p q z : Port} {X Y Z W : Frame}

/-- The incoming port at a jump from 2 to 3. -/
def Surge (b t x : Nat) (p : Port) : Prop :=
  p.f=1 ∧ ((x=5 ∧ p.a+7=2^t ∧ p.j=0 ∧ p.z+4=b+p.i) ∨
           (x=7 ∧ p.a+9=2^t ∧ p.j=1 ∧ p.z+5=b+p.i))

theorem Turn.high (w : Turn b t 3 x y p) (band : Band b r)
    (pace : Pace r n t) (cap : y+1=b) (previous : n=1 → x≤1) :
    n=2 ∧ t=r+2 ∧ Surge b t x p := by
  obtain ⟨f,u,F,A⟩ := w
  unfold Finishes at F
  have total := band.exactB
  have size := band.size
  rcases pace with ⟨n1,rfl⟩|⟨n2,rfl⟩
  · have bound := Nat.mul_le_mul_right (2^(r+3)) (previous n1)
    rw [Nat.pow_add] at f A bound
    omega
  · have h4 : 4≤x → 4*2^(r+2)≤x*2^(r+2) := Nat.mul_le_mul_right _
    have h5 : 5≤x → 5*2^(r+2)≤x*2^(r+2) := Nat.mul_le_mul_right _
    have h6 : 6≤x → 6*2^(r+2)≤x*2^(r+2) := Nat.mul_le_mul_right _
    have h7 : 7≤x → 7*2^(r+2)≤x*2^(r+2) := Nat.mul_le_mul_right _
    have h8 : 8≤x → 8*2^(r+2)≤x*2^(r+2) := Nat.mul_le_mul_right _
    have u4 : x≤4 → x*2^(r+2)≤4*2^(r+2) := Nat.mul_le_mul_right _
    have u5 : x≤5 → x*2^(r+2)≤5*2^(r+2) := Nat.mul_le_mul_right _
    have u6 : x≤6 → x*2^(r+2)≤6*2^(r+2) := Nat.mul_le_mul_right _
    have u7 : x≤7 → x*2^(r+2)≤7*2^(r+2) := Nat.mul_le_mul_right _
    unfold Surge
    rw [Nat.pow_add] at f A h4 h5 h6 h7 h8 u4 u5 u6 u7 ⊢
    omega

theorem Turn.two (w : Turn b t 2 x y p) (band : Band b r)
    (pace : Pace r n t) (prev : n=2 → 0<x) (cap : y≤7) :
    p.f=0 ∧ 1≤y ∧ x≤2 ∧
    (5≤y → 1≤p.a ∧ p.a≤5 ∧ p.z+1≤y) ∧
    (y=1 → p.a+2=2^t ∧ p.j=1 ∧ p.i=0 ∧ p.z+1=b ∧ (n=2 → x=1)) ∧
    (y≤2 → (n=1 → x=0) ∧ (n=2 → x=1) ∧ ((p.a+2=2^t ∧ p.j=1) ∨ (p.a=0 ∧ p.j=0 ∧ p.z≤1))) := by
  obtain ⟨f,u,F,A⟩ := w
  unfold Finishes at F
  have total := band.exactB
  have size := band.size
  have M : (n=1 ∧ 2^t=b+1) ∨ (n=2 ∧ 2*2^t=b+1) := by
    rcases pace with ⟨h,rfl⟩|⟨h,rfl⟩ <;> rw [Nat.pow_add] <;> omega
  have hb : 3≤x → 3*2^t≤x*2^t := Nat.mul_le_mul_right _
  have xs : x≤2 := by omega
  rcases (show x=0 ∨ x=1 ∨ x=2 by omega) with eq|eq|eq <;> rw [eq] at A <;> omega

variable {R S T U V : Frame}

theorem Edge.toThree (w : Edge b r X Y) (band : Band b r)
    (a : Edge b r R X) (d : Edge b r Y Z) (ys : Y.s=3) :
    X.s=2 ∧ (X.q=5 ∨ X.q=7) ∧
    ∃ p, Surge b (r+2) X.q p ∧ Body b (r+2) X Y p := by
  obtain ⟨t,p,F,G⟩ := w.shape band
  rcases F with h|⟨pace,T⟩
  · omega
  rw [ys] at T
  obtain ⟨s,rfl,H⟩ := T.high band pace ((d.cap band).1 ys) (a.cap band).2.2.1
  refine ⟨s,?_,p,H,G⟩
  unfold Surge at H
  omega

theorem Edge.toTwo (w : Edge b r X Y) (band : Band b r)
    (a : Edge b r R X) (d : Edge b r Y Z) (ys : Y.s=2) :
    X.q≤2 ∧ 0<Y.q ∧
    ∃ t p, Body b t X Y p ∧ Pace r X.s t ∧ p.f=0 ∧
      (5≤Y.q → 1≤p.a ∧ p.a≤5 ∧ p.z+1≤Y.q) ∧
      (Y.q=1 → p.a+2=2^t ∧ p.j=1 ∧ p.i=0 ∧ p.z+1=b ∧ (X.s=2 → X.q=1)) ∧
      (Y.q≤2 → (X.s=1 → X.q=0) ∧ (X.s=2 → X.q=1) ∧ ((p.a+2=2^t ∧ p.j=1) ∨ (p.a=0 ∧ p.j=0 ∧ p.z≤1))) := by
  obtain ⟨t,p,F,G⟩ := w.shape band
  rcases F with h|⟨pace,T⟩
  · omega
  rw [ys] at T
  obtain ⟨f,n,x,rest⟩ := T.two band pace
    (fun h => ((a.cap band).2.2.2.1 h).1) ((d.cap band).2.1 ys)
  exact ⟨x,n,t,p,G,pace,f,rest⟩

theorem Edge.afterOne (w : Edge b r X Y) (band : Band b r)
    (a : Edge b r R X) (d : Edge b r Y Z) (xs : X.s=1) : Y.s=2 := by
  have first := (a.cap band).2.2.1 xs
  have size := band.size
  have hy := w.stop.1.1
  have cap := w.stop.2.2.2
  by_cases last : Y.s=3
  · have := (w.toThree band a d last).1;omega
  obtain ⟨t,p,S,_⟩ := w.shape band
  rcases S with h|⟨pace,T⟩
  · omega
  · have := T.low band pace;omega

theorem Edge.beforeOne (w : Edge b r X Y) (band : Band b r)
    (a : Edge b r R X) (ys : Y.s=1) : X.s=3 := by
  have first := (a.cap band).2.2.1
  have size := band.size
  obtain ⟨t,p,S,_⟩ := w.shape band
  rcases S with h|⟨pace,T⟩
  · omega
  · have := T.low band pace;omega
end MersenneRate
