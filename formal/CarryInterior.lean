import ShiftEdge

/-! The aggregate carry equation is reversible for pair sums away
from the two extreme ranges. A split leaves a visible trace. -/
namespace Shift.Pre
open PowerRoots
set_option maxHeartbeats 2600000
variable {b m x y a f c d r : Nat}

theorem divergence (z : Pre b m x y a f c d) (diff : a≠d) :
    2≤m ∧ (y+1=b ∨ 2*y+4≤m ∨ 4*b≤2*y+m) := by
  induction z with
  | beginAt => contradiction
  | @more m x s a f c d i j k l p q prev col ih =>
    have h := prev.bounds
    unfold Col at col
    by_cases eq : i=l
    · have := ih (by omega)
      omega
    omega

theorem noSplit (z : Pre b m x y a f c d)
    (h : m≤y+2) (t : y+m≤2*b) (ne : y+1≠b) : a=d := by
  by_cases eq : a=d
  · exact eq
  have := z.divergence eq
  omega

theorem cold (hb : 1<b) (z : Pre b m x y a f c d) (no : a=0) (edge : y=0) :
    x=0 ∧ c=0 ∧ d=0 ∧ f=0 := by
  induction z with
  | beginAt => omega
  | @more m x s a f c d i j k l p q prev col ih =>
    unfold Col at col
    have := ih (by omega) (by omega)
    omega

theorem hot (hb : 1<b) (z : Pre b m x y a f c d) (no : a+1=m) (edge : y+2=2*b) :
    x+2=2*b ∧ c+1=m ∧ d+1=m ∧ f+1=m := by
  induction z with
  | beginAt => omega
  | @more m x s a f c d i j k l p q prev col ih =>
    unfold Col at col
    have := ih (by omega) (by omega)
    omega

theorem constantLow (r : Nat) (hb : 1<b) : Pre b (2^r) 0 0 0 0 0 0 := by
  induction r with
  | zero => exact beginAt _
  | succ r ih =>
    rw [Nat.pow_succ']
    exact more ih (by unfold Col;omega : Col b 0 0 0 0 0 0 0)

theorem constantHigh (r : Nat) (hb : 1<b) :
    let a := 2^r-1
    Pre b (2^r) (2*b-2) (2*b-2) a a a a := by
  induction r with
  | zero => exact beginAt _
  | succ r ih =>
    have h : Col b (2*b-2) 1 1 1 1 (b-1) (b-1) := by unfold Col;omega
    have p := more ih h
    have pos := Nat.two_pow_pos r
    rw [show b-1+(b-1)=2*b-2 by omega,
      show 2*(2^r-1)+1=2^(r+1)-1 by rw [Nat.pow_succ];omega] at p
    dsimp only
    simpa only [Nat.pow_succ'] using p

theorem retreat {s i j k : Nat} (hb : 1<b)
    (bits : i≤1 ∧ j≤1 ∧ k≤1) (sz : s≤2*b-2) (lim : y≤2*b-2)
    (col : y+2*(b*i)=2*s+k+j) :
    ∃ u v, u+v=y ∧ Col b s i j k i u v := by
  refine ⟨s+k-b*i,s+j-b*i,?_⟩
  unfold Col
  rcases (show i=0 ∨ i=1 by omega) with e|e <;>
    rcases (show j=0 ∨ j=1 by omega) with rfl|rfl <;>
    rcases (show k=0 ∨ k=1 by omega) with rfl|rfl <;> rw [e] at col ⊢ <;>
    simp at col ⊢ <;> omega

theorem decouple (hb : 1<b) (r : Nat) (xs : x≤2*b-2) (ys : y≤2*b-2)
    (codes : a<2^r ∧ f<2^r ∧ c<2^r)
    (h : 2^r≤y+2) (t : y+2^r≤2*b)
    (eq : y+b*(a+a)=2^r*x+c+f) : Pre b (2^r) x y a f c a := by
  induction r generalizing a f c y with
  | zero =>
    simp at codes
    obtain ⟨rfl,rfl,rfl⟩ := codes
    simp at eq
    subst y
    exact beginAt _
  | succ r ih =>
    rw [Nat.pow_succ'] at codes h t eq ⊢
    let u := 2^r*x + c/2 + f/2
    let v := b*(a/2+a/2)
    have te : y+2*(b*(a%2))+2*v=2*u+c%2+f%2 := by
      have z := congrArg (b*·) (show a=2*(a/2)+a%2 by omega)
      unfold u v
      rw [Nat.mul_assoc] at eq
      simp only [Nat.mul_add,Nat.mul_left_comm b 2] at eq z ⊢
      omega
    have valid : v≤u ∧ u≤v+(2*b-2) := by
      have lo : 2≤2^r ∨ 2^r=1 := by have := Nat.two_pow_pos r;omega
      rcases lo with e|e
      · rcases (show a%2=0 ∨ a%2=1 by omega) with w|w <;> rw [w] at te <;>
          simp only [Nat.mul_zero,Nat.mul_one] at te <;> omega
      have hz : a/2+a/2=0 := by omega
      unfold v u
      rw [hz,e,Nat.mul_zero,Nat.one_mul]
      omega
    have turn : y+2*(b*(a%2))=2*(u-v)+c%2+f%2 := by omega
    have mid : 2^r≤u-v+2 ∧ u-v+2^r≤2*b := by
      rcases (show a%2=0 ∨ a%2=1 by omega) with w|w <;> rw [w] at turn <;>
        simp only [Nat.mul_zero,Nat.mul_one] at turn <;> omega
    have old : Pre b (2^r) x (u-v) (a/2) (f/2) (c/2) (a/2) :=
      ih (by omega) (by omega) mid.1 mid.2 (show u-v+v=u by omega)
    obtain ⟨p,q,g,step⟩ := retreat hb (by omega) (by omega) ys turn
    have win := more old step
    rw [g,show 2*(a/2)+a%2=a by omega,show 2*(c/2)+c%2=c by omega,
      show 2*(f/2)+f%2=f by omega] at win
    exact win

theorem regular (hb : 1<b) (xs : x≤2*b-2) (ys : y≤2*b-2)
    (codes : a<2^r ∧ f<2^r ∧ c<2^r)
    (h : 2^r≤y+2) (t : y+2^r≤2*b) (ne : y+1≠b) :
    Pre b (2^r) x y a f c d ↔ a=d ∧ y+b*(a+d)=2^r*x+c+f := by
  constructor
  · exact fun z => ⟨z.noSplit h t ne,z.total⟩
  rintro ⟨rfl,H⟩
  exact decouple hb r xs ys codes h t H

#print axioms regular
#print axioms divergence
#print axioms decouple
end Shift.Pre
