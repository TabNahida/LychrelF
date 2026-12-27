import Std

/-! A cyclic string of cuts has at most one compatible sequence of
opposite sums. If the coefficients repeat sooner, both streams repeat
at the same shorter spacing. Either the high or the low side may shift. -/
namespace CutTime
abbrev Trace := Nat → Int
def Period (f : Trace) (n : Nat) := ∀ i, f (i+n)=f i

structure Gates where
  high : Trace
  low : Trace
  a : Trace
  c : Trace
  positive : ∀ i, 0<high i ∧ 0<low i
  simple : ∀ i, high i=1 ∨ low i=1

structure Path (g : Gates) where
  sum : Trace
  h : Trace
  l : Trace
  top : ∀ i, sum i=g.high i*h i+g.a i
  bottom : ∀ i, sum i=g.low i*l i+g.c i
  step : ∀ i, sum (i+1)=h i+l i

variable {g : Gates} {p s i : Nat} {x y : Path g}

theorem expand (lt : x.sum i<y.sum i) :
    y.sum i-x.sum i < y.sum (i+1)-x.sum (i+1) := by
  obtain ⟨pos,more⟩ := g.positive i
  have hl : x.h i<y.h i := by
    by_cases q : y.h i≤x.h i
    · have := Int.mul_le_mul_of_nonneg_left q (Int.le_of_lt pos)
      rw [x.top i,y.top i] at lt
      omega
    omega
  have ll : x.l i<y.l i := by
    by_cases q : y.l i≤x.l i
    · have := Int.mul_le_mul_of_nonneg_left q (Int.le_of_lt more)
      rw [x.bottom i,y.bottom i] at lt
      omega
    omega
  rw [x.step,y.step]
  rcases g.simple i with e|e
  · rw [x.top i,y.top i,e,Int.one_mul,Int.one_mul]
    omega
  rw [x.bottom i,y.bottom i,e,Int.one_mul,Int.one_mul]
  omega

theorem rigid (pos : 0<p) (u : Period x.sum p) (v : Period y.sum p)
    (i : Nat) : y.sum i≤x.sum i := by
  by_cases lt : x.sum i<y.sum i
  · have gap (n : Nat) :
        y.sum i-x.sum i+(n:Int)≤y.sum (i+n)-x.sum (i+n) := by
      induction n with
      | zero => simp
      | succ n ih =>
        have step := expand (x:=x) (y:=y) (i:=i+n) (by omega)
        rw [←Nat.add_assoc];omega
    have h := gap p
    rw [u,v] at h
    omega
  omega

theorem unique (pos : 0<p) (u : Period x.sum p) (v : Period y.sum p) :
    x.sum=y.sum ∧ x.h=y.h ∧ x.l=y.l := by
  have same : x.sum=y.sum :=
    funext fun i => Int.le_antisymm (rigid pos v u i) (rigid pos u v i)
  refine ⟨same,?_,?_⟩
  · funext i
    have e := congrFun same i
    rw [x.top,y.top] at e
    exact Int.eq_of_mul_eq_mul_left (Int.ne_of_gt (g.positive i).1) (by omega)
  · funext i
    have e := congrFun same i
    rw [x.bottom,y.bottom] at e
    exact Int.eq_of_mul_eq_mul_left (Int.ne_of_gt (g.positive i).2) (by omega)

theorem shorter (pos : 0<p) (u : Period x.sum p)
    (A : Period g.a s) (C : Period g.c s)
    (H : Period g.high s) (L : Period g.low s) :
    Period x.sum s ∧ Period x.h s ∧ Period x.l s := by
  let y : Path g := {
    sum := fun i => x.sum (i+s)
    h := fun i => x.h (i+s)
    l := fun i => x.l (i+s)
    top := fun i => by rw [x.top,H,A]
    bottom := fun i => by rw [x.bottom,L,C]
    step := fun i => by rw [show i+1+s=i+s+1 by omega,x.step] }
  have v : Period y.sum p := by
    intro i
    change x.sum (i+p+s)=x.sum (i+s)
    rw [show i+p+s=i+s+p by omega,u]
  obtain ⟨q,h,l⟩ := unique pos v u
  exact ⟨fun i => congrFun q i,fun i => congrFun h i,fun i => congrFun l i⟩

#print axioms unique
#print axioms shorter
end CutTime
