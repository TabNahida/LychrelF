import Init
/-! Four-step cuts. The time order of an inner cut is L,O,H,O.
The high carries of L,O,O are a,i,j. Their low entries are d,f,z.
The high-shift entry is (u,v). All digits are integers in [0,b). -/
namespace NeutralFour

structure N where
  a : Int
  d : Int
  i : Int
  f : Int
  u : Int
  v : Int
  j : Int
  z : Int
  deriving DecidableEq, Repr

def step (b : Int) (m n : N) : Prop :=
  ∃ x y p q r s t w : Int,
    0 ≤ x ∧ x < b ∧ 0 ≤ y ∧ y < b ∧ 0 ≤ p ∧ p < b ∧ 0 ≤ q ∧ q < b ∧
    0 ≤ r ∧ r < b ∧ 0 ≤ s ∧ s < b ∧ 0 ≤ t ∧ t < b ∧ 0 ≤ w ∧ w < b ∧
    0 ≤ n.a ∧ n.a ≤ 1 ∧ 0 ≤ n.i ∧ n.i ≤ 1 ∧ 0 ≤ n.j ∧ n.j ≤ 1 ∧
    -1 ≤ n.u ∧ n.u < b ∧
    y = t+w-b*m.a+n.a ∧
    ((t+w+m.d = 0 ∧ n.d = -x) ∨ (t+w+m.d = b ∧ n.d = 1-x)) ∧
    q = x+y-b*m.i+n.i ∧
    ((n.f=0 ∧ p=x+y+m.f) ∨ (n.f=1 ∧ p=x+y+m.f-b)) ∧
    ((s=m.u ∧ n.u=p+q) ∨ (s=m.u+1 ∧ n.u=p+q-b)) ∧
    ((n.v=0 ∧ r=p+q+m.v) ∨ (n.v=1 ∧ r=p+q+m.v-b)) ∧
    w = r+s-b*m.j+n.j ∧
    ((n.z=0 ∧ t=r+s+m.z) ∨ (n.z=1 ∧ t=r+s+m.z-b))

def cap (b : Int) (m : N) : Prop :=
   m.i=m.f ∧ 0 ≤ m.u+m.v ∧ m.u+m.v < b ∧
   2*(2*(m.u+m.v)-b*m.j+m.z)-b*m.a+m.d=0
/-- Exterior in reverse, time order O,H,O,H. In this encoding
(a,f),(i,v) are ordinary high and low bits. The two deferred
offsets and low bits are (d,j),(u,z). The first argument is the
known deeper state. The output is one step closer to the ends. -/
def back (b : Int) (n m : N) : Prop :=
  ∃ x y p q r s t w : Int,
    0 ≤ x ∧ x < b ∧ 0 ≤ y ∧ y < b ∧ 0 ≤ p ∧ p < b ∧ 0 ≤ q ∧ q < b ∧
    0 ≤ r ∧ r < b ∧ 0 ≤ s ∧ s < b ∧ 0 ≤ t ∧ t < b ∧ 0 ≤ w ∧ w < b ∧
    0 ≤ m.f ∧ m.f ≤ 1 ∧ 0 ≤ m.v ∧ m.v ≤ 1 ∧
    0 ≤ m.j ∧ m.j ≤ 1 ∧ 0 ≤ m.z ∧ m.z ≤ 1 ∧
    -1 ≤ m.d ∧ m.d < b ∧ -1 ≤ m.u ∧ m.u < b ∧
    x = t+w+m.f-b*n.f ∧ p = x+y+m.j-b*n.j ∧
    r = p+q+m.v-b*n.v ∧ t = r+s+m.z-b*n.z ∧
    ((m.a=0 ∧ y=t+w+n.a) ∨ (m.a=1 ∧ y=t+w-b+n.a)) ∧
    ((q=m.d ∧ n.d=x+y) ∨ (q=m.d+1 ∧ n.d=x+y-b)) ∧
    ((m.i=0 ∧ s=p+q+n.i) ∨ (m.i=1 ∧ s=p+q-b+n.i)) ∧
    ((w=m.u ∧ n.u=r+s) ∨ (w=m.u+1 ∧ n.u=r+s-b))

/-- At the exterior endpoint both ordinary high bits and the first low bit agree.
This necessary condition also admits the complemented endpoint. -/
def rim (n : N) : Prop := n.a = n.i ∧ n.a = n.f

inductive Reaches (go : N → N → Prop) (stop : N → Prop) : N → Prop
  | done {x} : stop x → Reaches go stop x
  | next {x y} : go x y → Reaches go stop y → Reaches go stop x

theorem exclude {go : N → N → Prop} {stop : N → Prop} {x : N} (P : N → Prop)
    (closed : ∀ a, P a → ¬stop a ∧ ∀ u, go a u → P u)
    (start : P x) : ¬ Reaches go stop x := by
  intro h
  induction h with
  | done hit => exact (closed _ start).1 hit
  | next e _ ih => exact ih ((closed _ start).2 _ e)

def inside (b a c d : Int) : N := ⟨1,1-b,1-a,a,b*c-1,c,1-d,d⟩
def outside (b a c d : Int) : N := ⟨1-a,b*c-1,1-d,a,-1,d,c,0⟩

/-- Neutral entries 0 ≤ a,c,d ≤ 1, with the last bit set to zero.
Time starts just after the low shift. -/
def feasible (b a c d : Int) : Prop :=
    Reaches (step b) (cap b) (inside b a c d) ∧
    Reaches (back b) rim (outside b a c d)

end NeutralFour
