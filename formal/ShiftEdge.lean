import PowerRoots

/-! Read the carry bits at a fixed cut in chronological order as a
binary integer. The column sum before the last step can then be
recovered without an automaton whose size grows with the base. -/
namespace Shift
open PowerRoots
set_option maxHeartbeats 1800000
variable {b m x y a f c d : Nat}

/-- Before the last addition. The first two codes at a cut are those
on the high and low sides. The last two are at the following cut. -/
inductive Pre (b : Nat) : Nat → Nat → Nat → Nat → Nat → Nat → Nat → Prop where
  | beginAt (x : Nat) : Pre b 1 x x 0 0 0 0
  | more {m x s a f c d i j k l p q : Nat}
      (prev : Pre b m x s a f c d) (col : Col b s i j k l p q) :
      Pre b (2*m) x (p+q) (2*a+i) (2*f+j) (2*c+k) (2*d+l)

theorem Pre.bounds (z : Pre b m x y a f c d) :
    a < m ∧ f < m ∧ c < m ∧ d < m := by
  induction z with
  | beginAt => decide
  | more _ col ih => unfold Col at col; omega

theorem Pre.total (z : Pre b m x y a f c d) :
    y + b*(a+d) = m*x + c + f := by
  induction z with
  | beginAt => simp
  | @more m x s a f c d i j k l p q prev col ih =>
    obtain ⟨_,_,_,_,_,_,_,hp,hq⟩ := col
    have u : s+k=b*i+p := by rcases hp with ⟨rfl,_⟩|⟨rfl,_⟩ <;> simp <;> omega
    have v : s+j=b*l+q := by rcases hq with ⟨rfl,_⟩|⟨rfl,_⟩ <;> simp <;> omega
    simp only [Nat.mul_add, Nat.mul_assoc, Nat.mul_left_comm b 2] at ih ⊢
    omega

theorem Pre.stuck (z : Pre b m x y a f c d) (no : a = 0) :
    (f = 0 → d = 0) ∧ (0 < d → b-1 ≤ y) ∧
      (f%2 = 1 → 0 < d → y=b-1 ∧ d%2=1) := by
  induction z with
  | beginAt => simp
  | @more m x s a f c d i j k l p q prev col ih =>
    obtain ⟨hs,hi,hj,hk,hl,hp,hq,u,v⟩ := col
    obtain ⟨e,g,_⟩ := ih (by omega)
    have lim : s < b := by omega
    have g' : 0 < d → s=b-1 := by omega
    omega

theorem invertCol {s i j k l p q : Nat} (col : Col b s i j k l p q) :
    Col b (2*b-2-s) (1-i) (1-j) (1-k) (1-l) (b-1-p) (b-1-q) := by
  unfold Col at *
  rcases col with ⟨_,_,_,_,_,_,_,(⟨_,_⟩|⟨_,_⟩),(⟨_,_⟩|⟨_,_⟩)⟩ <;> omega

theorem Pre.invert (z : Pre b m x y a f c d) :
    Pre b m (2*b-2-x) (2*b-2-y) (m-1-a) (m-1-f) (m-1-c) (m-1-d) := by
  induction z with
  | beginAt => exact .beginAt _
  | @more m x s a f c d i j k l p q prev col ih =>
    have t := ih.more (invertCol col)
    have h := prev.bounds
    unfold Col at col
    rw [show 2*b-2-(p+q)=b-1-p+(b-1-q) by omega,
        show 2*m-1-(2*a+i)=2*(m-1-a)+(1-i) by omega,
        show 2*m-1-(2*f+j)=2*(m-1-f)+(1-j) by omega,
        show 2*m-1-(2*c+k)=2*(m-1-c)+(1-k) by omega,
        show 2*m-1-(2*d+l)=2*(m-1-d)+(1-l) by omega]
    exact t

structure Cut where
  h : Nat
  l : Nat
  a : Nat
  f : Nat
  u : Nat
  v : Nat
  deriving DecidableEq, Repr

variable {s t : Cut}

/-- The high digit at a cut and the low digit immediately before it,
the two preceding carry codes and the two final carries. -/
def inv (b : Nat) (s : Cut) : Cut :=
  ⟨b-1-s.h,b-1-s.l,b-1-s.a,b-1-s.f,1-s.u,1-s.v⟩

def Edge (b : Nat) (s t : Cut) : Prop :=
  s.h < b ∧ t.l < b ∧ ∃ y, Pre b b (s.h+t.l) y s.a s.f t.a t.f ∧
    Col b y s.u s.v t.u t.v t.h s.l

theorem Edge.limits (z : Edge b s t) :
    s.h < b ∧ s.l < b ∧ s.a < b ∧ s.f < b ∧ s.u ≤ 1 ∧ s.v ≤ 1 ∧
    t.h < b ∧ t.l < b ∧ t.a < b ∧ t.f < b ∧ t.u ≤ 1 ∧ t.v ≤ 1 := by
  obtain ⟨_,_,y,p,q⟩ := z
  have := p.bounds
  unfold Col at q
  omega

theorem Edge.invert (z : Edge b s t) : Edge b (inv b s) (inv b t) := by
  obtain ⟨h,l,y,p,q⟩ := z
  refine ⟨by simp [inv]; omega, by simp [inv]; omega, _, ?_, invertCol q⟩
  simp only [inv,show b-1-s.h+(b-1-t.l)=2*b-2-(s.h+t.l) by omega]
  exact p.invert

end Shift
