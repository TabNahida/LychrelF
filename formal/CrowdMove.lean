import CrowdFace
import CrowdAges

/-! Follow an interval of fixed sums by omitting a and b columns at the
two ends of the whole symmetric row. The two endpoints evolve alike. -/
namespace DecimalCrowds.Face
open DecimalRoots
open DecimalTypical (Frame head loss after new_head inward)
open Middle (lower upper)
set_option maxHeartbeats 2400000
variable {c : Bool} {x a b i t : Nat} {v : Nat → Frame → Nat}

structure Strip (c : Bool) (x a b : Nat) : Prop where
  room : 3 ≤ a
  far : 3 ≤ b
  all : ∀ i, a ≤ i → i+b < W x → sum c x i = 18

theorem Strip.flip (z : Strip c x a b) : Strip c x b a := by
  refine ⟨z.far,z.room,?_⟩
  intro j l h
  have r : sum c x (W x-1-j) = sum c x j := by
    have eq : Q x (W x-1-j) = Q x j := DecimalTypical.reflect (show j < W x by omega)
    rw [shade,shade,eq]
  rw [←r]
  exact z.all _ (by omega) (by omega)

theorem good (c x i) : valid (here c x i) :=
  ⟨cap c x _,cap c x _,cap c x _⟩

def price (v : Nat → Frame → Nat) (c : Bool) (x i : Nat) := v (Q x 0) (here c x i)

theorem Strip.cost (z : Strip c x a b) (cert : Gauge v) (space : a+b+2 ≤ W x) :
    3*advance c x a + price v c x a ≤ 5*E x + price v c (T x) (a+advance c x a) := by
  have p : 0 < x := Middle.positive ten (show 0 < W x by omega)
  have h := cert.step _ _ (upper ten x 1) (down c x (a-3))
    (Middle.outer_pos ten p) (qb x 0) (good c x a) (ub x 1) (bit c x (a-3))
  have f := (actual c z.room (by omega) (z.all a (by omega) (by omega))
    (z.all (a+1) (by omega) (by omega))).2
  have e : E x = (Q x 0+upper ten x 1)/10 :=
    (DecimalTypical.small_high (i:=0) (Middle.width_pos ten p)).2
  dsimp only at h
  rw [←e] at h
  unfold price
  have eq : Q (T x) 0 = head (Q x 0) (upper ten x 1) := new_head p
  rw [f,eq]
  exact h

theorem Strip.emit (z : Strip c x a b) (space : a+b+2 ≤ W x)
    (le : a+advance c x a ≤ i) (lt : i+b < W x) :
    left c (T x) i = 9 := by
  rw [(small_low c x i).1,z.all i (by omega) lt]
  have q : down c x i = 1 := by
    by_cases l : i = a
    · subst i
      have h := (actual c z.room (by omega) (z.all a (by omega) lt)
        (z.all (a+1) (by omega) (by omega))).1
      have := bit c x a
      unfold advance loss at le
      rw [←h] at le
      split at le
      · omega
      split at le <;> omega
    have m := (small_low c x (i-1)).2
    rw [show i-1+1=i by omega,z.all (i-1) (by omega) (by omega)] at m
    have := bit c x (i-1)
    omega
  rw [q]

theorem Strip.step (z : Strip c x a b) (space : a+b+2 ≤ W x) :
    Strip c (T x) (a+advance c x a) (b+advance c x b) := by
  refine ⟨by have := z.room; omega,by have := z.far; omega,?_⟩
  intro j l h
  have p : 0 < x := Middle.positive ten (show 0 < W x by omega)
  have w := plus x p
  have ca := (advance_bounds c x a).1
  have cb := (advance_bounds c x b).1
  have e := z.emit space l (by omega)
  have f := z.flip.emit (by omega) (i:=W (T x)-1-j) (by omega) (by omega)
  have k : right c (T x) j = left c (T x) (W (T x)-1-j) := by
    unfold right left
    have eq : H (T x) j = L (T x) (W (T x)-1-j) :=
      Middle.reflected _ (show j < W (T x) by omega)
    rw [eq]
  rw [sum,e,k,f]

theorem Strip.track (z : Strip c x a b) (cert : Gauge v) (p : 0 < x)
    (room : 3*(a+b+2)+7*(W (O x t)-W x)+12 ≤ 3*W x) :
    ∃ r s, Strip c (O x t) r s ∧
      3*r + price v c x a ≤ 3*a + 5*(W (O x t)-W x) + price v c (O x t) r ∧
      3*s + price v c x b ≤ 3*b + 5*(W (O x t)-W x) + price v c (O x t) s := by
  induction t with
  | zero =>
    rw [show O x 0 = x from rfl]
    exact ⟨a,b,z,by omega,by omega⟩
  | succ t ih =>
    have w := plus _ (ow x t p)
    rw [succ] at room ⊢
    have d := (width_between x t).1
    obtain ⟨r,s,u,h₁,h₂⟩ := ih (by omega)
    have m (i) : price v c (O x t) i ≤ 6 :=
      cert.span _ _ (Middle.outer_pos ten (ow x t p)) (qb _ _) (good _ _ _)
    have a₁ := m r
    have a₂ := m s
    have sp : r+s+2 ≤ W (O x t) := by omega
    have f := u.cost cert sp
    have g := u.flip.cost cert (by omega)
    exact ⟨_,_,u.step sp,by omega,by omega⟩

#print axioms Strip.track
end DecimalCrowds.Face
