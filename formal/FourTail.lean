import FourPrefix

/-!
The fourth pair cannot pass through two adjacent third-pair switches
while its value stays b-1. A suffix of four incoming bits suffices.
-/
namespace FourPair
set_option maxHeartbeats 1600000
variable {b t A F H D x y z r a j k l i m n h : Nat}

theorem Lane.pad (w : Lane b x y (t+1) 0 F H D) (full : F+1=2^(t+1))
    (start : b≤x+11) (size : 61≤b) :
    (x+1=b ∧ y+1=b) ∨ 2*b≤y+21 := by
  induction t generalizing y F H D with
  | zero =>
    obtain ⟨v,a,f,h,d,k,l,j,m,p,e,es⟩ := w.last
    cases p
    have := e.bits
    have ks : k=0 := by omega
    have ls : l=1 := by omega
    subst k l
    rcases (show m=0 ∨ m=1 by omega) with rfl|rfl <;>
      simp only [Cell,Gate,Out,Nat.mul_zero,Nat.mul_one] at e <;> omega
  | succ t ih =>
    obtain ⟨v,a,f,h,d,k,l,j,m,p,e,es⟩ := w.last
    have := e.bits
    rw [Nat.pow_succ _ (t+1)] at full
    have ks : k=0 := by omega
    have ls : l=1 := by omega
    have az : a=0 := by omega
    subst k l a
    have prev := ih p (by omega)
    have ms : m=1 := by have := e.1;unfold Gate Out at this;omega
    subst m
    simp only [Cell,Gate,Out,Nat.mul_zero,Nat.mul_one] at e
    omega

theorem Lane.outer (w : Lane b x y (r+2) A F H D) (band : Region b r)
    (low : b≤x+11) (tiny : A≤8) (f : F+3=4*2^r) :
    x+1=b ∧
    ((A=2 → y+1=b) ∧ (A=4 → y≤4) ∧ A≠6 ∧ (A=3 → y=0) ∧ (A≤1 → 2*b≤y+3)) := by
  have size := band.size
  obtain ⟨u,hu⟩ := Nat.exists_eq_add_of_le band.rank
  rw [show r=u+3 by omega] at w f
  rw [Nat.pow_add] at f
  obtain ⟨v3,a3,f3,h3,d3,k3,l3,j3,m3,p3,e3,z3⟩ := w.last
  obtain ⟨v2,a2,f2,h2,d2,k2,l2,j2,m2,p2,e2,z2⟩ := p3.last
  obtain ⟨v1,a1,f1,h1,d1,k1,l1,j1,m1,p1,e1,z1⟩ := p2.last
  obtain ⟨v0,a0,f0,h0,d0,k0,l0,j0,m0,p0,e0,z0⟩ := p1.last
  have := e3.bits
  have := e2.bits
  have := e1.bits
  have := e0.bits
  have zero : a0=0 := by omega
  have f0h : f0+1=2^(u+1) := by rw [Nat.pow_succ]; omega
  have l0h : l0=1 := by omega
  have l1h : l1=1 := by omega
  have l2h : l2=0 := by omega
  have l3h : l3=1 := by omega
  subst a0 l0 l1 l2 l3
  have pre := p0.pad f0h low size.2
  have k0out := e0.1.2.2.2.1
  have k1out := e1.1.2.2.2.1
  unfold Out at k0out k1out
  have step := e0.below
  have main : x+1=b ∧ v0+1=b := by omega
  refine ⟨main.1,?_⟩
  have edge : m0=1 := by have := e0.1;unfold Gate Out at this;omega
  subst m0
  by_cases top : k0=1
  · omega
  have k0h : k0=0 := by omega
  subst k0
  simp only [Cell,Gate,Out,Nat.mul_zero,Nat.mul_one] at e0
  have second : v1+1=b := by omega
  have m1h : m1=1 := by have := e1.1;unfold Gate Out at this;omega
  subst m1
  have k2out := e2.1.2.2.2.1
  unfold Out at k2out
  by_cases high : k1=1
  · subst k1
    simp only [Cell,Gate,Out,Nat.mul_one] at e1
    have t2 : v2=0 := by omega
    have := e2.below
    have := e3.below
    have t3 : v3≤1 := by
      have p := e2.2
      omega
    have q := e3.2
    omega
  · have t1 : k1=0 := by omega
    subst k1
    simp only [Cell,Gate,Out,Nat.mul_zero,Nat.mul_one] at e1
    have t2 : v2+1=b := by omega
    have mm : m2=0 := by have := e2.1;unfold Gate Out at this;omega
    subst m2
    by_cases high' : k2=1
    · subst k2
      simp only [Cell,Gate,Out,Nat.mul_zero,Nat.mul_one] at e2
      have mm : m3=1 := by have := e3.1;unfold Gate Out at this;omega
      subst m3
      rcases (show k3=0 ∨ k3=1 by omega) with rfl|rfl <;>
        simp only [Cell,Gate,Out,Nat.mul_zero,Nat.mul_one] at e3 <;> omega
    · have hz : k2=0 := by omega
      subst k2
      simp only [Cell,Gate,Out,Nat.mul_zero] at e2
      have large : v3=2*b-2 := by omega
      have bits := e3.1
      unfold Gate Out at bits
      have out : m3=1 := by omega
      have out' : k3=1 := by omega
      subst m3 k3
      simp only [Cell,Nat.mul_one] at e3
      omega

variable {X Y Z : Rim}

def Mark (b : Nat) (X Y : Rim) : Prop :=
  b≤Y.v+9 ∧ (b≤X.v+11 → X.v+1=b ∧ (Y.v+1=b → X.u+10=2*b ∧ Y.u+8=2*b))

theorem Link.mark (w : Link b r X Y) (band : Region b r)
    (after : TightU b Y) : Mark b X Y := by
  have size := band.size
  cases w.view band with
  | make U V I J K M j i m h n third lane gate last one two =>
    have lim := lane.bounds.1
    rw [Nat.pow_add] at lim
    unfold TightU at after
    obtain ⟨sw,f⟩ := band.pin (by omega) (by omega) (by omega) third gate one
    unfold Switch at sw
    have tiny : I≤8 := by omega
    have bits := last.bits
    have lt : U+9≥b+b*j := by
      rcases sw with ⟨_,mm,jj,_⟩|⟨_,mm,jj,_⟩ <;>
        subst m j <;> simp only [Nat.mul_zero,Nat.mul_one] at one ⊢ <;> omega
    have bound : b≤Y.v+9 := by
      have out := last.2.2.2.2
      unfold Out at out
      rcases (show n=0 ∨ n=1 by omega) with rfl|rfl <;>
        simp only [Nat.mul_zero,Nat.mul_one] at two <;> omega
    refine ⟨bound,?_⟩
    intro low
    obtain ⟨first,q2,q4,q6⟩ := lane.outer band low tiny f
    refine ⟨first,?_⟩
    intro endval
    rcases sw with ⟨s,mm,jj,q⟩|⟨s,mm,jj,q⟩
    · subst m j
      simp only [Nat.mul_one] at one two
      unfold Gate Out at last
      rcases (show n=0 ∨ n=1 by omega) with rfl|rfl <;>
        simp only [Nat.mul_zero,Nat.mul_one] at two <;> omega
    · omega

theorem Link.ready (w : Link b r X Y) (band : Region b r)
    (lo : Y.u+8≤2*b) (hi : 2*b≤Y.u+12) (low : b≤X.v+11) : X.v+1=b := by
  cases w.view band with
  | make U V I J K M j i m h n third lane gate _ one =>
    have lim := lane.bounds.1
    rw [Nat.pow_add] at lim
    obtain ⟨sw,f⟩ := band.pin lo hi (by omega) third gate one
    unfold Switch at sw
    exact (lane.outer band low (by omega) f).1


theorem Lane.leading (w : Lane b x y r A F H D) (start : x+1<b) :
    r=0 ∨ 2*A+2≤2^r := by
  induction w with
  | nil => exact .inl rfl
  | @snoc u y t A F H D k l j m prev e ih =>
    rw [Nat.pow_succ]
    have := e.bits
    rcases ih with h|h
    · subst t
      have s : u=x ∧ A=0 := by cases prev; exact ⟨rfl,rfl⟩
      have out := e.1
      unfold Gate Out at out
      omega
    · omega

/-- Leaving the smaller deficit, the fourth sum cannot remain b-1.
At a deficit of nine we need the side of the inequality as well. -/
theorem Link.depart (w : Link b r X Y) (band : Region b r)
    (lo : Y.u+8≤2*b) (hi : 2*b≤Y.u+12) (eight : X.u+8=2*b) (low : b≤X.v+11) :
    b≤Y.v+11 ∧ Y.v+1≠b ∧ (Y.u+9=2*b → Y.v+1<b) := by
  have size := band.size
  cases w.view band with
  | make U V I J K M j i m h n third lane gate last one two =>
    have lim := lane.bounds.1
    rw [Nat.pow_add] at lim
    obtain ⟨sw,f⟩ := band.pin lo hi (by omega) third gate one
    unfold Switch at sw
    obtain ⟨first,q2,q4,q6,q3,q1⟩ := lane.outer band low (by omega) f
    have mm : m=1 := by omega
    have jj : j=1 := by omega
    subst m j
    simp only [Nat.mul_one] at one two
    unfold Gate Out at last
    rcases (show n=0 ∨ n=1 by omega) with rfl|rfl <;>
      simp only [Nat.mul_zero,Nat.mul_one] at two <;> omega

theorem Link.stop (w : Link b r X Y) (band : Region b r)
    (lo : Y.u+8≤2*b) (hi : 2*b≤Y.u+16)
    (low : b≤X.v+11) (away : X.v+1≠b) (nine : X.u+9=2*b → X.v+1<b) : False := by
  have size := band.size
  have total := band.exactB
  cases w.view band with
  | make U V I J K M j i m h n third lane gate _ one =>
    have lim := lane.bounds.1
    rw [Nat.pow_add] at lim
    have bits := gate.bits
    unfold Gate Out at gate
    have facts : J+3=4*2^r ∧ (I≤8 ∨ (X.u+9=2*b ∧ 4*2^r≤I+4)) := by
      rcases (show m=0 ∨ m=1 by omega) with rfl|rfl
      · rw [Nat.mul_zero] at one
        have d : 2*b-X.u=10 := by
          by_cases u : 2*b-X.u≤9
          · have := Nat.mul_le_mul_right (2^r) u
            omega
          by_cases l : 11≤2*b-X.u
          · have := Nat.mul_le_mul_right (2^r) l
            omega
          omega
        rw [d] at third
        omega
      · rw [Nat.mul_one] at one
        have d : 2*b-X.u≤9 := by
          by_cases l : 10≤2*b-X.u
          · have := Nat.mul_le_mul_right (2^r) l
            omega
          omega
        rcases (show 2*b-X.u=8 ∨ 2*b-X.u=9 by omega) with u|u <;>
          rw [u] at third <;> omega
    rcases facts with ⟨f,small|large⟩
    · exact away (lane.outer band low small f).1
    · have := lane.leading (nine large.1)
      rw [Nat.pow_add] at this
      omega

theorem Gate.digits {x : Nat} (w : Gate b x k l j m) :
    b*k≤x+j ∧ x+j<b*k+b ∧ b*m≤x+l ∧ x+l<b*m+b := by
  have := w.bits
  unfold Gate Out at w
  rcases (show k=0 ∨ k=1 by omega) with rfl|rfl <;>
    rcases (show m=0 ∨ m=1 by omega) with rfl|rfl <;>
    simp only [Nat.mul_zero,Nat.mul_one] <;> omega

theorem Increase.arrive (e : Increase b X Y) (band : Region b r)
    (head : Y.s=1 ∧ Y.q+1=b) (tu : TightU b Y) : b≤Y.v+11 := by
  have size := band.size
  have jump := e.rise.1
  have update := e.rise.2 head.1
  unfold EndpointGrowth.Jump at jump
  unfold TightU at tu
  cases e with
  | make k j l i m h n o _ _ _ lo q u v one two =>
    have sizeQ := q.digits
    have sizeU := u.digits
    have sizeV := v.digits
    have top : b*k+b≤X.q+j+3 := by
      have := q.bits
      unfold Gate Out at q
      rcases (show k=0 ∨ k=1 by omega) with rfl|rfl <;>
        simp only [Nat.mul_zero,Nat.mul_one] at * <;> omega
    have same : m=j := by
      have := u.bits
      unfold Gate Out at u
      rcases (show m=0 ∨ m=1 by omega) with rfl|rfl <;>
        simp only [Nat.mul_zero,Nat.mul_one] at * <;> omega
    subst m
    have := u.bits
    omega

end FourPair
