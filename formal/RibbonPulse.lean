import RibbonAlternating
import RibbonTable

/-! In the remaining ternary patterns a 0,1,2 occurs as a unit.
The distances between successive zeros can be compared without
putting a bound on the intervening string of ones. -/
namespace Ribbon
open Overlap
set_option maxHeartbeats 7000000
variable {X Y : Word} {i j d e k u v : Nat}

theorem turn (dx : Digits 3 X) (h : Within X revPul) : Within (bar 3 X) pul := by
  intro i
  have f : ∀ a : Fin 27, revPul.testBit a.val=true → pul.testBit (26-a.val)=true := by decide
  have a : tag (bar 3 X) i=26-tag X i := by
    have := dx i
    have := dx (i+1)
    have := dx (i+2)
    unfold tag bar
    omega
  rw [a]
  exact f ⟨_,tag_lt dx i⟩ (h i)

theorem pulse (dx : Digits 3 X) (h : Within X pul) (i) :
    (X i=0 → X (i+1)=1 ∧ X (i+2)=2) ∧
    (X (i+2)=2 → X i=0) ∧
    (X i=2 → X (i+1)=1 ∧ X (i+2)=1) := by
  have f : ∀ a : Fin 27, pul.testBit a.val=true →
      (a.val/9=0 → a.val/3%3=1 ∧ a.val%3=2) ∧
      (a.val%3=2 → a.val/9=0) ∧ (a.val/9=2 → a.val/3%3=1 ∧ a.val%3=1) := by decide
  obtain ⟨a,b,c⟩ := decode dx i
  rw [←a,←b,←c]
  exact f ⟨_,tag_lt dx i⟩ (h i)

theorem zeroPulse (hu : 0<u) (px : Period X u) (dx : Digits 3 X)
    (nx : ¬FlatWord X) (h : Within X pul) : ∃ i, X i=0 := by
  apply Classical.byContradiction
  intro e
  have m (i) : X i=1 := by
    have f : X (i+(u+u-2)+2)≠2 := fun t => e ⟨_,(pulse dx h _).2.1 t⟩
    rw [show i+(u+u-2)+2=i+u+u by omega,px,px] at f
    have g : X i≠0 := fun t => e ⟨i,t⟩
    have := dx i
    omega
  exact nx fun i => (m i).trans (m 0).symm

structure Gap (X : Word) (i d : Nat) : Prop where
  long : 5≤d
  start : X i=0
  one : X (i+1)=1
  two : X (i+2)=2
  rest : ∀ t, 3≤t → t<d → X (i+t)=1
  stop : X (i+d)=0
  last : X (i+d+1)=1 ∧ X (i+d+2)=2

theorem Gap.before (g : Gap X i d) (t : Nat) (l : 0<t) (r : t<d) : X (i+t)≠0 := by
  rcases show t=1 ∨ t=2 ∨ 3≤t by omega with a|a|a
  · rw [a,g.one];decide
  · rw [a,g.two];decide
  rw [g.rest _ a r]
  decide

theorem firstGap (dx : Digits 3 X) (p : Within X pul) (a : X i=0)
    (pos : 0<d) (b : X (i+d)=0) : ∃ e, e≤d ∧ Gap X i e := by
  induction d using Nat.strongRecOn with
  | ind d ih =>
    by_cases w : ∃ j, 0<j ∧ j<d ∧ X (i+j)=0
    · obtain ⟨j,l,r,g⟩ := w
      obtain ⟨e,x,y⟩ := ih j r l g
      exact ⟨e,by omega,y⟩
    have n (j) (l : 0<j) (r : j<d) : X (i+j)≠0 := fun h => w ⟨j,l,r,h⟩
    obtain ⟨f,g⟩ := (pulse dx p i).1 a
    obtain ⟨h,k⟩ := (pulse dx p (i+2)).2.2 g
    change X (i+3)=1 at h
    change X (i+4)=1 at k
    have long : 5≤d := by
      rcases show d=1 ∨ d=2 ∨ d=3 ∨ d=4 ∨ 5≤d by omega with rfl|rfl|rfl|rfl|l <;> omega
    refine ⟨d,Nat.le_refl _,⟨long,a,f,g,?_,b,(pulse dx p _).1 b⟩⟩
    intro t l r
    have y := n t (by omega) r
    have z : X (i+t)≠2 := by
      intro e
      rw [show i+t=i+(t-2)+2 by omega] at e
      exact n (t-2) (by omega) (by omega) ((pulse dx p _).2.1 e)
    have := dx (i+t)
    omega

/-- Two 1,1 columns restore the entering pair of carries. -/
theorem across (p : Nat → State) (n : Nat)
    (h : ∀ t, i≤t → t<i+2*n → Line 3 1 1 (p t) (p (t+1))) :
    p (i+2*n)=p i := by
  have pair : ∀ a b c : State, Line 3 1 1 a b → Line 3 1 1 b c → c=a := by decide
  induction n with
  | zero => rfl
  | succ n ih =>
    have a := h (i+2*n) (by omega) (by omega)
    have b := h (i+2*n+1) (by omega) (by omega)
    rw [show i+2*(n+1)=i+2*n+1+1 by omega, pair _ _ _ a b]
    exact ih fun t l r => h t l (by omega)

theorem oddLeft (a : Gap X i d) (b : Gap Y j e) (l : d≤e) (h : Windows X Y (min d e+1))
    (odd : d%2=1) : False := by
  have s := a.long
  obtain ⟨p,g⟩ := h (i+2) j
  unfold Shift at g
  have k := g 0 (by omega)
  have m := g 1 (by omega)
  have n := g 2 (by omega)
  simp only [Nat.add_zero,a.two,b.start] at k
  rw [show i+2+1=i+3 by omega,a.rest 3 (by omega) (by omega),b.one] at m
  rw [show i+2+2=i+4 by omega,a.rest 4 (by omega) (by omega),b.two] at n
  have f : ∀ w x y z : State, Line 3 2 0 w x → Line 3 1 1 x y → Line 3 1 2 y z → z=0 :=
    by decide +kernel
  have q : p 3=0 := f _ _ _ _ k m n
  have join : 3+2*((d-5)/2)=d-2 := by omega
  have c : p (d-2)=0 := by
    rw [←join,←q]
    apply across
    intro t u v
    have w := g t (by omega)
    rwa [show i+2+t=i+(2+t) by omega,a.rest _ (by omega) (by omega),
      b.rest _ (by omega) (by omega)] at w
  have y := g (d-2) (by omega)
  rw [show i+2+(d-2)=i+d by omega,a.stop,b.rest _ (by omega) (by omega),c] at y
  exact (show ∀ z : State, ¬Line 3 0 1 0 z by decide) _ y

theorem oddRight (a : Gap X i d) (b : Gap Y j e) (l : e≤d) (h : Windows X Y (min d e+1))
    (odd : e%2=1) : False := by
  have s := b.long
  let t := e-4
  have join : 1+2*((e-5)/2)=t := by unfold t;omega
  obtain ⟨p,g⟩ := h (i+(d-t)) (j+2)
  unfold Shift at g
  have w := g 0 (by omega)
  have lo : 3≤d-t := by unfold t;omega
  simp only [Nat.add_zero,a.rest _ lo (by omega),b.two] at w
  have q : p t=p 1 := by
    rw [←join]
    apply across
    intro r u v
    have z := g r (by omega)
    rwa [show i+(d-t)+r=i+(d-t+r) by omega,show j+2+r=j+(2+r) by omega,
      a.rest _ (by omega) (by omega),b.rest _ (by omega) (by unfold t at *;omega)] at z
  have k := g t (by omega)
  have m := g (t+1) (by omega)
  have n := g (t+2) (by omega)
  rw [show i+(d-t)+t=i+d by omega,show j+2+t=j+(e-2) by unfold t;omega,
    a.stop,b.rest _ (by omega) (by omega),q] at k
  rw [show i+(d-t)+(t+1)=i+d+1 by omega,show j+2+(t+1)=j+(e-1) by unfold t;omega,
    a.last.1,b.rest _ (by omega) (by omega)] at m
  rw [show i+(d-t)+(t+2)=i+d+2 by omega,show j+2+(t+2)=j+e by unfold t;omega,
    a.last.2,b.stop] at n
  have f : ∀ w x y z : State, Line 3 0 1 w x → Line 3 1 1 x y → Line 3 2 0 y z → w=3 :=
    by decide +kernel
  have r : p 1=3 := f _ _ _ _ k m n
  rw [r] at w
  exact (show ∀ z : State, ¬Line 3 1 2 z 3 by decide) _ w

end Ribbon
