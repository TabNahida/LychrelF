import MiddleGrowth

/-! Two successive opposite sums and the cuts on their two sides.
A cut stores a high offset plus one, and an ordinary low carry.
No reachability hypothesis on the boundaries is needed. -/
namespace DecimalStrip
set_option maxHeartbeats 400000

structure Gate where
  a : Nat
  c : Nat
  deriving DecidableEq

structure Pair where
  x : Nat
  y : Nat
  deriving DecidableEq

def Gate.good (s : Gate) (d : Nat) : Prop := s.a ≤ d ∧ s.c ≤ 1

def Cell (d : Nat) (s t : Gate) (q h l : Nat) : Prop :=
  q ≤ 18 ∧ h ≤ 9 ∧ l ≤ 9 ∧
  q+10*s.a = d*h+t.a+9 ∧ q+s.c = l+10*t.c

def Move (d : Nat) (s m t : Gate) (u v : Pair) : Prop :=
  s.good d ∧ m.good d ∧ t.good d ∧
  ∃ h l i j, Cell d s m u.x h l ∧ Cell d m t u.y i j ∧
    v.x = h+l ∧ v.y = i+j

variable {s m r t : Gate} {u v w z : Pair} {d : Nat}

/-- The sum of the two differences after giving the first one weight ten
is zero modulo eleven. -/
def Compatible (u w : Pair) : Prop := ∃ a b : Nat, u.x+w.y+11*a=w.x+u.y+11*b

/-- A gain of one digit rules out distinct inputs of this shape, provided
they have at least one common preceding step. -/
def Separate (u w : Pair) : Prop :=
  u.y = w.y → u.y ≠ 9 → u.x ≠ w.x+11 ∧ w.x ≠ u.x+11

def Together (d : Nat) (u v w z : Pair) : Prop :=
  ∃ s m r t, Move d s m t u v ∧ Move d s r t w z

theorem equal_pair (a : u.x = w.x) (b : u.y = w.y) : u = w := by
  cases u; cases w; simp_all

theorem equal_gate (a : s.a = t.a) (b : s.c = t.c) : s = t := by
  cases s; cases t; simp_all


theorem unique_low {q c k r x y : Nat} (a : q+c=x+10*k)
    (b : q+c=y+10*r) (i : x≤9) (j : y≤9) : k=r ∧ x=y := by omega

theorem unique_high {q a m r b h i p x y : Nat} (bit : d=1 ∨ d=10)
    (e : q+10*a=d*h+m+9) (f : q+10*a=d*i+r+9)
    (g : p+10*m=d*x+b+9) (k : p+10*r=d*y+b+9)
    (u : x≤9) (v : y≤9) : m=r ∧ h=i ∧ x=y := by
  rcases bit with rfl|rfl
  · omega
  omega

theorem deterministic (b : d=1 ∨ d=10) (e : Move d s m t u v)
    (f : Move d s r t u z) : m=r ∧ v=z := by
  obtain ⟨_,_,_,h,l,i,j,⟨_,_,lb,a,c⟩,⟨_,ib,_,p,q⟩,x,y⟩ := e
  obtain ⟨_,_,_,H,L,I,J,⟨_,_,Lb,A,C⟩,⟨_,Ib,_,P,Q⟩,X,Y⟩ := f
  obtain ⟨ma,rfl,rfl⟩ := unique_high b a A p P ib Ib
  obtain ⟨mc,rfl⟩ := unique_low c C lb Lb
  have same := equal_gate ma mc
  subst r
  exact ⟨rfl,equal_pair (by omega) (by omega)⟩

theorem gain_inner_aux {x y a b p q c e r h : Nat}
    (l : x + c = p + 10*r) (v : y + e = q + 10*r)
    (i : x≤18) (j : y≤18) (u : p≤9) (w : q≤9) (s : c≤1) (t : e≤1)
    (m : x + 10*a = 10*b+h+9) (k : ∃ z d, y+10*z=10*d+h+9) : x=y := by
  obtain ⟨z,d,k⟩ := k
  rcases Nat.eq_zero_or_pos r with f|f <;> omega

theorem nine_carry {c b x y t : Nat} (q : 9+c=x+10*t)
    (r : 9+b=y+10*t) (i : c≤1) (j : b≤1) (u : x≤9) (v : y≤9) :
    c=b := by
  by_cases f : t=0 <;> omega

theorem same_carry {c a x y i j : Nat} (v : x+a=i+10*c)
    (w : y+a=j+10*c) (A : a≤1) (I : i≤9) (J : j≤9) :
    (x≤9 ∧ y≤9) ∨ (9≤x ∧ 9≤y) := by
  by_cases f : c=0 <;> omega

theorem gain_inner (e : Move 10 s m t u v) (f : Move 10 s r t w z) :
    u.y = w.y ∧ (u.y=9 → (u.x≤9 ∧ w.x≤9) ∨ (9≤u.x ∧ 9≤w.x)) := by
  obtain ⟨⟨_,sc⟩,⟨_,mc⟩,_,h,l,i,j,⟨_,_,lb,_,c⟩,⟨ib,_,jb,p,q⟩,_,_⟩ := e
  obtain ⟨_,⟨_,rc⟩,_,H,L,I,J,⟨_,_,Lb,_,C⟩,⟨Ib,_,Jb,P,Q⟩,_,_⟩ := f
  have b := gain_inner_aux q Q ib Ib jb Jb mc rc
    p ⟨r.a,I,P⟩
  refine ⟨b,?_⟩
  intro h9
  rw [← b] at Q
  rw [h9] at q Q
  have same := nine_carry q Q mc rc jb Jb
  rw [←same] at C
  exact same_carry c C sc lb Lb

theorem law {q h l : Nat} (b : d=1 ∨ d=10) (m : Cell d s t q h l) :
    d*(h+l)+9+t.a+(10*d)*t.c=(d+1)*q+10*s.a+d*s.c := by
  obtain ⟨_,_,_,e,f⟩ := m
  rcases b with rfl|rfl <;> omega

theorem leading_range {q h l : Nat} (a : m.a≤10) (e : Cell 10 s m q h l) :
    h ≤ s.a ∧ s.a ≤ h+1 := by
  obtain ⟨qp,_,_,b,_⟩ := e
  -- The two bounds use 0 ≤ q ≤ 18.
  omega

theorem gain_output (e : Together 10 u v w z) :
    Compatible v z ∧ Separate v z := by
  obtain ⟨s,m,r,t,e,f⟩ := e
  obtain ⟨_,⟨ma,_⟩,_,h,l,i,j,E,F,x,y⟩ := e
  obtain ⟨_,⟨ra,_⟩,_,H,L,I,J,U,V,X,Y⟩ := f
  constructor
  · have ee := law (.inr rfl) E
    have ff := law (.inr rfl) F
    have uu := law (.inr rfl) U
    have vv := law (.inr rfl) V
    rw [←x] at ee
    rw [←y] at ff
    rw [←X] at uu
    rw [←Y] at vv
    refine ⟨u.x+v.y+z.x+w.y+r.a+10*r.c, w.x+z.y+v.x+u.y+m.a+10*m.c, ?_⟩
    omega
  · have a := leading_range ma E
    have b := leading_range ra U
    have i0 := E.2.2.1
    have j0 := U.2.2.1
    unfold Separate
    omega

theorem gain_input (e : Together 10 u v w z) (a : Compatible u w)
    (b : Separate u w) : u=w := by
  obtain ⟨s,m,r,t,e,f⟩ := e
  obtain ⟨same,central⟩ := gain_inner e f
  obtain ⟨_,_,_,_,_,_,_,⟨x,_⟩,_⟩ := e
  obtain ⟨_,_,_,_,_,_,_,⟨y,_⟩,_⟩ := f
  obtain ⟨k,j,rk⟩ := a
  apply equal_pair _ same
  by_cases cy : u.y=9
  · have d := central cy
    omega
  · have d := b same cy
    omega

/-- If the second output sum coincides, a change in its high carry
forces the common sum to be nine. -/
theorem equal_second {c k h l i j : Nat} (a : m.a≤1) (b : m.c≤1)
    (A : r.a≤1) (B : r.c≤1) (z : t.a≤1) (Z : t.c≤1)
    (e : Cell 1 m t c h l) (f : Cell 1 r t k i j)
    (g : h+l=i+j) : m.c=r.c ∧ (m.a=r.a ∨ h+l=9) := by
  have eq := law (.inl rfl) e
  have eq' := law (.inl rfl) f
  have same : m.c=r.c := by omega
  refine ⟨same, ?_⟩
  obtain ⟨_,p,q,E,F⟩ := e
  obtain ⟨_,P,Q,U,V⟩ := f
  by_cases x : m.a=r.a
  · exact Or.inl x
  right
  have d : m.a=0 ∧ r.a=1 ∨ m.a=1 ∧ r.a=0 := by omega
  have dt : t.c=0 ∨ t.c=1 := by omega
  rcases d with d|d <;> rcases dt with z0|z0 <;> omega

theorem ordinary_output (e : Together 1 u v w z) (a : Compatible u w) :
    Compatible v z ∧ Separate v z := by
  obtain ⟨s,m,r,t,e,f⟩ := e
  obtain ⟨_,⟨ma,mc⟩,⟨ta,tc⟩,h,l,i,j,E,F,x,y⟩ := e
  obtain ⟨_,⟨ra,rc⟩,_,H,L,I,J,U,V,X,Y⟩ := f
  have ee := law (.inl rfl) E
  have uu := law (.inl rfl) U
  rw [←x] at ee
  rw [←X] at uu
  constructor
  · have ff := law (.inl rfl) F
    have vv := law (.inl rfl) V
    rw [←y] at ff
    rw [←Y] at vv
    obtain ⟨k,j0,z0⟩ := a
    exact ⟨2*k+m.a+m.c,2*j0+r.a+r.c,by omega⟩
  · intro h1 h2
    obtain ⟨c,b⟩ := equal_second ma mc ra rc ta tc F V (by rw [←y,←Y,h1])
    have a0 : m.a=r.a := b.resolve_right (by rw [←y]; exact h2)
    omega

theorem ordinary_input (e : Together 1 u v w z) (b : v=z) : u=w := by
  subst z
  obtain ⟨s,m,r,t,e,f⟩ := e
  obtain ⟨_,⟨ma,mc⟩,⟨ta,tc⟩,h,l,i,j,E,F,x,y⟩ := e
  obtain ⟨_,⟨ra,rc⟩,_,H,L,I,J,U,V,X,Y⟩ := f
  have ee := law (.inl rfl) E
  have ff := law (.inl rfl) F
  have uu := law (.inl rfl) U
  have vv := law (.inl rfl) V
  rw [←x] at ee
  rw [←y] at ff
  rw [←X] at uu
  rw [←Y] at vv
  have c := (equal_second ma mc ra rc ta tc F V (by rw [←y,←Y])).1
  have g : m.a=r.a := by omega
  exact equal_pair (by omega) (by omega)

end DecimalStrip
