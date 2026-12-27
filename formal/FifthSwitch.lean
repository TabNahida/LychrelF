import FifthTurns

/-! A switch to outer sum three requires a nearly full third pair. -/
namespace MersenneRate
open EndpointGrowth hiding credit
open FourPair DyadicGap
set_option maxHeartbeats 2000000
variable {b r t m n g k x y a h u v j f d l i : Nat} {c e p q z : Port} {X Y Z W : Frame}

theorem smallZero (w : Lane b 0 y t a 0 h d) (size : 2^t≤b+1) (_hb : 31≤b) :
    a=0 ∧ y<2^t := by
  induction t generalizing y a h d with
  | zero => cases w;simp
  | succ t ih =>
    obtain ⟨u,A,F,H,D,k,l,j,m,p,e,eq⟩ := w.last
    have := e.bits
    have low : F=0 := by omega
    have lo : l=0 := by omega
    subst F l
    rw [Nat.pow_succ] at size ⊢
    have bound := ih p (by omega)
    have hi : k=0 := by have := e.1;unfold Gate Out at this;omega
    subst k
    have := e.2
    omega

theorem smallWord (w : Lane b x y (k+3) a 0 h d)
    (size : b+1≤2*2^(k+3)) (cap : a≤5) : x≤29 := by
  obtain ⟨u3,a3,f3,h3,d3,k3,l3,i3,m3,p3,e3,z3⟩ := w.last
  obtain ⟨u2,a2,f2,h2,d2,k2,l2,i2,m2,p2,e2,z2⟩ := p3.last
  obtain ⟨u1,a1,f1,h1,d1,k1,l1,i1,m1,p1,e1,z1⟩ := p2.last
  have := e1.bits
  have := e2.bits
  have := e3.bits
  have ca : a1=0 := by omega
  have cf : f1=0 := by omega
  subst a1 f1
  have E := zeroWord p1
  have ub : u1+1<2*b := by have := e1.1;unfold Gate at this;omega
  have H : 30≤x → 30*2^k≤x*2^k := Nat.mul_le_mul_right _
  rw [Nat.pow_add] at size
  have c1 := e1.2
  have g1 := e1.1
  have g2 := e2.1
  have cf : l1=0 := by omega
  subst l1
  unfold Gate Out at g1 g2
  apply Nat.le_of_not_lt
  intro bad
  have first : k1=1 := by omega
  have m : m1=1 := by omega
  subst k1 m1
  simp only [Nat.mul_one] at c1
  omega

theorem nearTop (w : Lane b x y t a 0 h d) (hi : a+1=2^t)
    (size : 2≤2^t) (cap : x≤b+6) (hb : 31≤b) :
    y+1=b ∨ y≤13 := by
  rcases (w.top hi rfl (by omega)).2 with h|⟨_,eq⟩
  · exact .inl h
  have bound := w.bounds
  have far := Nat.mul_le_mul_left (2*b-x-1) size
  have product : (2*b-x-1)*2^t=(2*b-x)*2^t-2^t := by rw [Nat.sub_mul,Nat.one_mul]
  rw [product] at far
  omega

theorem surgeLane (w : Lane b x y (r+2) a 1 h d)
    (band : Band b r) (big : 3≤r) (hi : a+7=2^(r+2) ∨ a+9=2^(r+2))
    (cap : x≤b+6) : a+9=2^(r+2) ∧ 2*b≤y+15 ∧ y+8≤2*b := by
  have hb := band.size.2
  obtain ⟨k,hk⟩ := Nat.exists_eq_add_of_le big
  rw [show r=k+3 by omega] at w hi ⊢
  rw [show k+3+2=k+1+4 by omega,Nat.pow_add] at hi ⊢
  obtain ⟨u4,a4,f4,h4,d4,k4,l4,i4,m4,p4,e4,z4⟩ := w.last
  obtain ⟨u3,a3,f3,h3,d3,k3,l3,i3,m3,p3,e3,z3⟩ := p4.last
  obtain ⟨u2,a2,f2,h2,d2,k2,l2,i2,m2,p2,e2,z2⟩ := p3.last
  obtain ⟨u1,a1,f1,h1,d1,k1,l1,i1,m1,p1,e1,z1⟩ := p2.last
  have := e1.bits
  have := e2.bits
  have := e3.bits
  have := e4.bits
  have ca : a1+1=2^(k+1) := by omega
  have cf : f1=0 := by omega
  subst f1
  have H := nearTop p1 ca (show 2≤2^(k+1) from Nat.pow_le_pow_right (by decide : 0<2) (by omega : 1≤k+1)) cap hb
  have al1 : l1=0 := by omega
  have al2 : l2=0 := by omega
  have al3 : l3=0 := by omega
  have ak4 : k4=1 := by omega
  have al4 : l4=1 := by omega
  subst l1 l2 l3 k4 l4
  have g1 := e1.1
  have g2 := e2.1
  have g3 := e3.1
  have g4 := e4.1
  unfold Gate Out at g1 g2 g3 g4
  have first : k1=0 := by
    apply Nat.eq_zero_of_not_pos
    intro bad
    have c1 : k1=1 := by omega
    have c2 : k2=0 := by omega
    have c3 : k3=0 := by omega
    have n1 : m1=0 := by omega
    have n2 : m2=0 := by omega
    subst k1 k2 m1 m2
    simp only [Cell,Nat.mul_zero,Nat.mul_one] at e1 e2
    omega
  have c2 : k2=1 := by omega
  have c3 : k3=1 := by omega
  have n1 : m1=0 := by omega
  subst k1 k2 k3 m1
  simp only [Cell,Nat.mul_zero] at e1
  have n2 : m2=1 := by omega
  subst m2
  simp only [Cell,Nat.mul_one] at e2
  have n3 : m3=1 := by omega
  subst m3
  simp only [Cell,Nat.mul_one] at e3
  have n4 : m4=1 := by omega
  subst m4
  simp only [Cell,Nat.mul_one] at e4
  omega

theorem surgeFour (w : Pair 31 4 x y p q) (rise : Surge 31 4 n p)
    (cap : x+2≤31+n) : y+6≤62 := by
  obtain ⟨u,L,G,E,H⟩ := w
  unfold Surge at rise
  rw [rise.1] at L
  obtain ⟨u4,a4,f4,h4,d4,k4,l4,i4,m4,p4,e4,z4⟩ := L.last
  obtain ⟨u3,a3,f3,h3,d3,k3,l3,i3,m3,p3,e3,z3⟩ := p4.last
  obtain ⟨u2,a2,f2,h2,d2,k2,l2,i2,m2,p2,e2,z2⟩ := p3.last
  obtain ⟨u1,a1,f1,h1,d1,k1,l1,i1,m1,p1,e1,z1⟩ := p2.last
  have := e1.bits
  have := e2.bits
  have := e3.bits
  have := e4.bits
  cases p1
  unfold Cell at e1 e2 e3 e4
  unfold Gate Out at e1 e2 e3 e4 G
  omega

theorem Pair.surge (w : Pair b (r+2) x y p q) (band : Band b r)
    (rise : Surge b (r+2) n p) (cap : x≤b+6) (fine : x+2≤b+n) : y+6≤2*b := by
  by_cases large : 3≤r
  case neg =>
    have := band.rank
    have eq : r=2 := by omega
    subst r
    have R := band.exactB
    have eq : b=31 := by omega
    subst b
    exact surgeFour w rise fine
  obtain ⟨u,L,G,E,H⟩ := w
  have size := band.size
  have := G.bits
  unfold Surge at rise
  rw [rise.1] at L
  have lane := surgeLane L band large (by omega) cap
  have jj : q.j=1 := by unfold Gate Out at G;omega
  rw [jj,Nat.mul_one] at E
  omega

theorem Pair.drop (w : Pair b (r+1) x y p q) (band : Band b r)
    (D : Drop b (r+1) n p) (cap : x+6≤2*b) :
    (n=0 ∧ b≤y+1 ∧ y+6≤2*b) ∨ (n=1 ∧ y=0) := by
  obtain ⟨u,L,G,E,H⟩ := w
  obtain ⟨a,f,j,d⟩ := D
  rw [f] at L
  have hb := band.size
  have total := band.exactB
  have endval : u+1=b ∨ u+6≤b := by
    rcases (L.top a rfl (by omega)).2 with hi|⟨_,eq⟩
    · exact .inl hi
    have high := L.bounds
    have bound := Nat.mul_le_mul_right (2^(r+1)) (show 6≤2*b-x by omega)
    rw [Nat.pow_add] at eq high bound
    omega
  have := G.bits
  rcases (show q.j=0 ∨ q.j=1 by omega) with bit|bit <;>
    simp only [bit,Gate,Out,Nat.mul_zero,Nat.mul_one] at G E <;> omega

theorem Pair.lowIn (w : Pair b t x y p q) (band : Band b r)
    (pace : Pace r n t) (hf : p.f=0) (lo : 1≤p.a) (hi : p.a≤5) :
    0<x ∧ x≤29 := by
  obtain ⟨u,L,G,E,H⟩ := w
  rw [hf] at L
  have hb := band.size
  have total := band.exactB
  have rank := band.rank
  have M : b+1≤2*2^t ∧ 2^t≤b+1 ∧ 3≤t := by
    rcases pace with ⟨_,rfl⟩|⟨_,rfl⟩ <;> rw [Nat.pow_add] <;> omega
  constructor
  · cases x with
    | zero => have := (smallZero L M.2.1 hb.2).1;omega
    | succ x => omega
  · obtain ⟨k,hk⟩ := Nat.exists_eq_add_of_le M.2.2
    rw [show t=k+3 by omega] at L M
    exact smallWord L M.1 hi

theorem penultimate (w : Lane b x y (t+1) a 0 h d)
    (hi : a+2=2^(t+1)) (x1 : b≤x+1 ∧ x+6≤2*b) (size : b≤2*2^t) : y+2=2*b := by
  obtain ⟨u,A,F,H,D,k,l,i,m,L,E,eq⟩ := w.last
  have := E.bits
  rw [Nat.pow_succ] at hi
  have cf : F=0 := by omega
  have ca : A+1=2^t := by omega
  have prev : u+1=b := by
    rcases (L.top ca cf (by omega)).2 with e|⟨_,eq⟩
    · exact e
    have high := L.bounds
    have bound := Nat.mul_le_mul_right (2^t) (show 6≤2*b-x by omega)
    omega
  have hi : k=0 := by omega
  have low : l=0 := by omega
  have mm : m=0 := by have := E.1;unfold Gate Out at this;omega
  subst k l m
  simp only [Cell,Gate,Out,Nat.mul_zero] at E
  omega

end MersenneRate
