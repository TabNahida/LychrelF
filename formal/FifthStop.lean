import FifthFourth

/-! A fifth pair cannot be carried through the surviving fourth-pair transitions. -/
namespace MersenneRate
open EndpointGrowth hiding credit
open FourPair DyadicGap
set_option maxHeartbeats 2000000
variable {b r t m n g k x y a h u v j f d l i : Nat} {c e p q z : Port} {X Y Z W : Frame}

theorem padStart (w : Lane b x y (t+2) 0 f h d) (upper : f+1=2^(t+2))
    (hx : b≤x+9) (hb : 31≤b) : x+1=b ∧ y+1=b := by
  induction t generalizing y f h d with
  | zero =>
    obtain ⟨u2,a2,f2,h2,d2,k2,l2,i2,m2,p2,e2,z2⟩ := w.last
    obtain ⟨u1,a1,f1,h1,d1,k1,l1,i1,m1,p1,e1,z1⟩ := p2.last
    have := e1.bits
    have := e2.bits
    cases p1
    have g1 := e1.1
    have g2 := e2.1
    unfold Gate Out at g1 g2
    have hi1 : k1=0 := by omega
    have hi2 : k2=0 := by omega
    have lo1 : l1=1 := by omega
    have lo2 : l2=1 := by omega
    subst k1 k2 l1 l2
    rcases (show m1=0 ∨ m1=1 by omega) with rfl|rfl <;>
      rcases (show m2=0 ∨ m2=1 by omega) with rfl|rfl <;>
      simp only [Cell,Gate,Out,Nat.mul_zero,Nat.mul_one] at e1 e2 <;> omega
  | succ t ih =>
    obtain ⟨u,A,F,H,D,k,l,i,m,P,E,eq⟩ := w.last
    have := E.bits
    have := P.bounds
    have aa : A=0 := by omega
    subst A
    rw [Nat.pow_succ _ (t+2)] at upper
    have prev := ih P (by omega)
    have G := E.1
    unfold Gate Out at G
    have high : k=0 := by omega
    have low : l=1 := by omega
    have mid : m=1 := by omega
    subst k l m
    simp only [Cell,Nat.mul_one,Nat.mul_zero] at E
    omega

theorem insidePad (w : Lane b x y r 0 f h d) (upper : f+1=2^r)
    (hx : b≤x+9) (band : Band b r) : x+1=b ∧ y+1=b := by
  obtain ⟨n,hn⟩ := Nat.exists_eq_add_of_le band.rank
  rw [show r=n+2 by omega] at w upper
  exact padStart w upper hx band.size.2

theorem littleTail (w : Lane b x y (r+2) a f h d)
    (band : Band b r) (bits : f+4=2^(r+2))
    (quiet : a≤3) (hx : b≤x+9) :
    x+1=b ∧ ((a=1 ∧ 2*b≤y+4) ∨ (a=2 ∧ y+2=2*b) ∨ (a=3 ∧ y+1=b)) := by
  have hb := band.size
  obtain ⟨u2,a2,f2,h2,d2,k2,l2,i2,m2,p2,e2,z2⟩ := w.last
  obtain ⟨u1,a1,f1,h1,d1,k1,l1,i1,m1,p1,e1,z1⟩ := p2.last
  have := e1.bits
  have := e2.bits
  rw [Nat.pow_add] at bits
  have aa : a1=0 := by omega
  have lo : l1=0 := by omega
  have li : l2=0 := by omega
  subst a1 l1 l2
  have top := insidePad p1 (by omega) hx band
  have m : m1=0 := by have := e1.1;unfold Gate Out at this;omega
  subst m1
  have g2 := e2.1
  unfold Gate Out at g2
  rcases (show k1=0 ∨ k1=1 by omega) with rfl|rfl <;>
    simp only [Cell,Gate,Out,Nat.mul_zero,Nat.mul_one] at e1 <;>
    rcases (show k2=0 ∨ k2=1 by omega) with rfl|rfl <;>
    rcases (show m2=0 ∨ m2=1 by omega) with rfl|rfl <;>
    simp only [Cell,Gate,Out,Nat.mul_zero,Nat.mul_one] at e2 <;> omega

theorem fullTail (w : Lane b x y (r+2) a f h d)
    (band : Band b r) (bits : f+4=2^(r+2))
    (high : a+1=2^(r+2)) (hx : x+7≤2*b) :
    x+8≠2*b ∧ y+1=b := by
  have hb := band.size
  have total := band.exactB
  obtain ⟨u2,a2,f2,h2,d2,k2,l2,i2,m2,p2,e2,z2⟩ := w.last
  obtain ⟨u1,a1,f1,h1,d1,k1,l1,i1,m1,p1,e1,z1⟩ := p2.last
  have := e1.bits
  have := e2.bits
  rw [Nat.pow_add] at bits high
  have ak1 : k1=1 := by omega
  have al1 : l1=0 := by omega
  have ak2 : k2=1 := by omega
  have al2 : l2=0 := by omega
  subst k1 l1 k2 l2
  have top := fullPair p1 (by omega) (by omega) (by omega)
  have lo := Nat.mul_le_mul_right (2^r) (show 7≤2*b-x by omega)
  have exact8 : x+8=2*b → (2*b-x)*2^r=8*2^r :=
    fun h => by rw [show 2*b-x=8 by omega]
  have bound := p1.bounds
  have g1 := e1.1
  have g2 := e2.1
  unfold Gate Out at g1 g2
  have mid : u1+1=b := by
    by_cases high' : b≤u1
    · have m : m1=1 := by omega
      subst m1
      simp only [Cell,Nat.mul_one] at e1
      omega
    omega
  have m : m1=0 := by omega
  subst m1
  simp only [Cell,Nat.mul_one,Nat.mul_zero] at e1
  have m : m2=0 := by omega
  subst m2
  simp only [Cell,Nat.mul_one,Nat.mul_zero] at e2
  omega

def Path (b r : Nat) (X Y : Frame) :=
  ∃ p q, Track b r X.v Y.v p ∧ Pair b (r+2) X.w Y.w p q

theorem Path.arrive (w : Path b r X Y) : b≤Y.w+9 := by
  obtain ⟨p,q,T,P⟩ := w
  have := T.1
  have := P.cap
  omega

theorem Path.exit (w : Path b r X Y) (band : Band b r)
    (hx : b≤X.w+9) (normal : X.v+14≠2*b) :
    X.w+1=b ∧ b≤Y.w ∧ (Y.v+14=2*b → Y.w+8=2*b) := by
  obtain ⟨p,q,⟨hz,_,_,bits,h|h⟩,P⟩ := w
  · obtain ⟨a,_,j,last⟩ := h
    have hb := band.size
    obtain ⟨u,L,G,E,H⟩ := P
    have := G.bits
    obtain ⟨sx,out⟩ := littleTail L band bits a hx
    have stop : b≤Y.w := by
      rcases (show q.j=0 ∨ q.j=1 by omega) with k|k <;>
        simp only [Gate,Out,k,Nat.mul_zero,Nat.mul_one] at G E <;> omega
    refine ⟨sx,stop,fun v => ?_⟩
    have := last v
    have i : p.i=1 := by unfold Gate Out at G;omega
    have k : q.j=1 := by unfold Gate Out at G;omega
    rw [k,Nat.mul_one] at E
    omega
  · omega

theorem Path.enter (w : Path b r X Y) (band : Band b r)
    (special : X.v+14=2*b) (cap : X.w+7≤2*b) :
    Y.v+14≠2*b ∧ X.w+8≠2*b ∧ Y.w+1≠b := by
  obtain ⟨p,q,⟨lower,_,up,bits,h|h⟩,u,L,G,E,H⟩ := w
  · omega
  have hb := band.size
  obtain ⟨ne,hi⟩ := fullTail L band bits h.1 cap
  have := G.bits
  rcases (show q.j=0 ∨ q.j=1 by omega) with k|k <;>
    simp only [Gate,Out,k,Nat.mul_zero,Nat.mul_one] at G E <;> omega

theorem Path.before (w : Path b r X Y) (special : Y.v+14=2*b) :
    Y.w+7≤2*b := by
  obtain ⟨p,q,T,P⟩ := w
  have := T.2.1 special
  have := P.cap
  omega

theorem noThree (band : Band b r) (a : Path b r X Y) (d : Path b r Y Z)
    (e : Path b r Z W) : False := by
  have hy : Y.v+14≠2*b := by
    intro y
    have I := d.enter band y (a.before y)
    exact I.2.2 (e.exit band d.arrive I.1).1
  have A := d.exit band a.arrive hy
  by_cases z : Z.v+14=2*b
  · exact (e.enter band z (d.before z)).2.1 (A.2.2 z)
  · have := (e.exit band d.arrive z).1
    omega
end MersenneRate
