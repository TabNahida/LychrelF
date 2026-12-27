import FifthThird

/-! The fourth pair is close to twice the base. One boundary value leaves the window at once. -/
namespace MersenneRate
open EndpointGrowth hiding credit
open FourPair DyadicGap
set_option maxHeartbeats 2000000
variable {b r t m n g k x y a h u v j f d l i : Nat} {c e p q z : Port} {X Y Z W : Frame}

/-- The high and low carries are both one on this prefix. -/
theorem fullPair (w : Lane b x y t a f h d) (hi : a+1=2^t) (lo : f+1=2^t)
    (cap : x+1<2*b) :
    d+1=2^t ∧ y+(2*b-x)*2^t+1=2*b+h+2^t := by
  induction w with
  | nil => simp;omega
  | @snoc u y t A F H D k l j m prev E ih =>
    have := E.bits
    have := prev.bounds
    rw [Nat.pow_succ] at hi lo ⊢
    have old := ih (by omega) (by omega)
    have hs : k=1 := by omega
    have ls : l=1 := by omega
    have ms : m=1 := by have := E.1;unfold Gate Out at this;omega
    subst k l m
    simp only [Cell,Nat.mul_one] at E
    rw [←Nat.mul_assoc]
    omega

def Fourth (b r x y : Nat) (p : Port) : Prop :=
  (x+9=2*b ∧ y+8=2*b) ∨
  (p.a<2^(r+2) ∧ p.f+4=2^(r+2) ∧
   ∃ u i, Gate b u i 0 p.i p.j ∧
     u+(2*b-x)*2^(r+2)+2=8*b+2^(r+2)+p.a ∧
     y+7+b*p.j=b+i+u ∧ p.z+b*i=u+p.i)

theorem Pair.fourth (w : Pair b (r+2) x y c p) (band : Band b r)
    (cap : x+1<2*b)
    (cf : c.f+2=2^(r+2)) (ca : c.a+4=2^(r+2)) (cj : c.j=0)
    (cz : c.z+7=b+c.i) : Fourth b r x y p := by
  have hb := band.size
  have total := band.exactB
  have bound := w.bounds.2.2.1
  obtain ⟨u,L,G,E,H⟩ := w
  have gb := G.bits
  rw [cj] at G E
  have fin : y+7+b*p.j=b+c.i+u := by omega
  obtain ⟨u2,a2,f2,h2,d2,k2,l2,i2,m2,p2,e2,z2⟩ := L.last
  obtain ⟨u1,a1,f1,h1,d1,k1,l1,i1,m1,p1,e1,z1⟩ := p2.last
  have := e1.bits
  have := e2.bits
  rw [Nat.pow_add] at cf ca
  have a : a1+1=2^r := by omega
  have f : f1+1=2^r := by omega
  have top := fullPair p1 a f cap
  have bits := p1.bounds
  have ak1 : k1=0 := by omega
  have al1 : l1=1 := by omega
  have ak2 : k2=0 := by omega
  have al2 : l2=0 := by omega
  subst k1 l1 k2 l2
  have g1 := e1.1
  have g2 := e2.1
  unfold Gate Out at g1 g2
  have m : m2=0 := by omega
  subst m2
  simp only [Cell,Nat.mul_zero] at e2
  by_cases mid : u1+1=b
  · left
    have m : m1=1 := by omega
    subst m1
    simp only [Cell,Nat.mul_zero,Nat.mul_one] at e1
    have hi : c.i=1 := by unfold Gate Out at G;omega
    have lo : p.j=1 := by unfold Gate Out at G;omega
    rw [lo,Nat.mul_one] at fin
    have le : 2*b-x≤8 → (2*b-x)*2^r≤8*2^r := Nat.mul_le_mul_right _
    have ge : 10≤2*b-x → 10*2^r≤(2*b-x)*2^r := Nat.mul_le_mul_right _
    omega
  · right
    have m : m1=0 := by omega
    subst m1
    simp only [Cell,Nat.mul_zero] at e1
    refine ⟨bound,?_,u,c.i,G,?_,fin,H⟩
    · rw [Nat.pow_add];omega
    · rw [Nat.pow_add,←Nat.mul_assoc]
      omega

theorem Fourth.window (w : Fourth b r x y p) (band : Band b r) :
    (x+9=2*b ∧ y+8=2*b) ∨ (x+13≤2*b ∧ 2*b≤x+17) := by
  rcases w with E|⟨bound,_,u,i,G,eq,_⟩
  · exact .inl E
  have size := G.1
  have hb := band.size
  have total := band.exactB
  have le : 2*b-x≤12 → (2*b-x)*2^(r+2)≤12*2^(r+2) := Nat.mul_le_mul_right _
  have ge : 18≤2*b-x → 18*2^(r+2)≤(2*b-x)*2^(r+2) := Nat.mul_le_mul_right _
  rw [Nat.pow_add] at eq bound le ge
  omega

theorem Column.fourth (w : Column b r X Y) (band : Band b r)
    (vx : X.v+1<2*b) : ∃ p q, Fourth b r X.v Y.v p ∧ Pair b (r+2) X.w Y.w p q := by
  obtain ⟨c,p,q,U,V,fc,ac,jc,zc⟩ := w
  exact ⟨p,q,U.fourth band vx fc ac jc zc,V⟩

def Window (b x n : Nat) : Prop := x+13≤2*b ∧ 2*b≤x+n

theorem Fourth.form (w : Fourth b r x y p) (band : Band b r) (next : Window b y 17) :
    Window b x 17 ∧ p.a<2^(r+2) ∧ p.f+4=2^(r+2) ∧ p.i≤1 ∧
    p.z+b+p.j=y+7+p.i ∧
    ((p.j=0 ∧ y+(2*b-x)*2^(r+2)+9=9*b+2^(r+2)+p.a) ∨
     (p.j=1 ∧ y+(2*b-x)*2^(r+2)+8=8*b+2^(r+2)+p.a)) := by
  have window := w.window band
  unfold Window at *
  rcases w with h|⟨bound,f,u,i,G,eq,E,H⟩
  · omega
  have := G.bits
  rcases (show i=0 ∨ i=1 by omega) with rfl|rfl <;>
    rcases (show p.j=0 ∨ p.j=1 by omega) with j|j <;>
    simp only [j,Gate,Out,Nat.mul_zero,Nat.mul_one] at G E H <;> omega

theorem Fourth.shrink (w : Fourth b r x y p) (band : Band b r)
    (next : Window b y 17) :
    Window b x 16 ∧ (2*b≤y+16 → Window b x 15) := by
  obtain ⟨win,bound,_,_,_,E⟩ := w.form band next
  have hb := band.size
  have total := band.exactB
  have ge : 17≤2*b-x → 17*2^(r+2)≤(2*b-x)*2^(r+2) := Nat.mul_le_mul_right _
  have ge' : 16≤2*b-x → 16*2^(r+2)≤(2*b-x)*2^(r+2) := Nat.mul_le_mul_right _
  rw [Nat.pow_add] at E bound ge ge'
  unfold Window at *
  omega

def Track (b r x y : Nat) (p : Port) :=
  b≤p.z+9 ∧ (y+14=2*b → p.z+6≤b) ∧ p.z+5≤b ∧ p.f+4=2^(r+2) ∧
    ((p.a≤3 ∧ x+14≠2*b ∧ (p.a=3 → p.j=0) ∧
       (y+14=2*b → p.a=0 ∨ (p.a=2 ∧ p.j=0 ∧ p.z+7=b+p.i))) ∨
     (p.a+1=2^(r+2) ∧ x+14=2*b ∧ y+15=2*b))

theorem Fourth.track (w : Fourth b r x y p) (band : Band b r)
    (next : Window b y 15) : Track b r x y p := by
  have next17 : Window b y 17 := by unfold Window at *;omega
  obtain ⟨_,bound,f,_,_,E⟩ := w.form band next17
  have tight := (w.shrink band next17).2 (by unfold Window at next;omega)
  have hb := band.size
  have total := band.exactB
  unfold Window at *
  unfold Track
  rw [Nat.pow_add] at E bound f ⊢
  rcases (show 2*b-x=13 ∨ 2*b-x=14 ∨ 2*b-x=15 by omega) with h|h|h <;>
    rw [h] at E <;> omega

end MersenneRate
