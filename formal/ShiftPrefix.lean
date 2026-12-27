import ShiftDetect

/-! Leading constraints for two shifts, allowing different delays. -/
namespace Shift
open Middle PowerRoots
set_option maxHeartbeats 2400000
variable {b m x y a f c d p q r j : Nat} {hb : 1 < b}

/-- With no incoming low carry, a complementary pair can remain
complementary or jump to two maximal digits. A jump cannot get back
in time. -/
theorem Pre.top (z : Pre b m x y a f c d) (zero : f=0) (edge : x=b-1) (lt : m≤b) :
    (y=b-1 ∧ a=m-1 ∧ c=m-1 ∧ d=0) ∨ 2*b ≤ y+m := by
  induction z with
  | beginAt => simp [edge]
  | @more m x s a f c d i j k l u v prev col ih =>
    have h := ih (by omega) edge (by omega)
    have := prev.bounds
    unfold Col at col
    omega

theorem Pre.two (z : Pre b m x y a f c d) (zero : f=0) (two : x=2)
    (lt : 3*m<2*b) : a=0 ∧ y<3*m := by
  induction z with
  | beginAt => omega
  | @more m x s a f c d i j k l u v prev col ih =>
    have h := ih (by omega) two (by omega)
    unfold Col at col
    omega

theorem Pre.topTwo (z : Pre b m x y a f c d)
    (two : x=2) (edge : y=b-1) (zero : f=0) (le : m≤b)
    (hi : 2*b<3*m) (start : b=m+a) : a=1 ∧ c=1 ∧ d=0 := by
  cases z with
  | beginAt => omega
  | @more m x s a f c d i j k l u v prev col =>
    have h := prev.two (by omega) two (by omega)
    have u0 := (prev.stuck h.1).1 (by omega)
    have t := prev.total
    rw [two,u0,h.1] at t
    simp [show f=0 by omega] at t
    have := prev.bounds
    unfold Col at col
    omega

theorem Pre.one (z : Pre b m x y a f c d)
    (zero : f=0) (a1 : a=1) (endB : y=b) : d=1 := by
  cases z with
  | beginAt => omega
  | @more m x s a f c d i j k l u v prev col =>
    have t := (prev.stuck (by omega)).1 (by omega)
    unfold Col at col
    omega

theorem lastColumn (s : Schedule hb x r) (ok : j<width hb x) :
    Col b (pair hb (atTime b x r) j) (up hb x j r) (down hb x j r)
      (up hb x (j+1) r) (down hb x (j+1) r)
      (high hb x (j+1)) (low hb (b*x) j) := by
  have h := col hb (n:=atTime b x r) (j:=j) (by rw [s.widths _ (by omega)]; exact ok)
  conv at h => arg 7; rw [s.last,s.hit,highMore hb s.pos]
  conv at h => arg 8; rw [s.hit]
  exact h

theorem nextBits (s : Schedule hb x r) : up hb x 1 r = high hb x 1 ∧ down hb x 1 r=1 := by
  have z := lastColumn s (nonempty hb s.pos)
  rw [show up hb x 0 r=1 from s.last, show down hb x 0 r=0 from rfl,zeroLast hb s.pos] at z
  simp only [Nat.zero_add] at z
  unfold Col at z
  omega

theorem secondCol (s : Schedule hb x r) (len : 1<width hb x) :
    Col b (pair hb (atTime b x r) 1) (high hb x 1) 1 (up hb x 2 r)
      (down hb x 2 r) (high hb x 2) (low hb x 0) := by
  have c := lastColumn s len
  rw [(nextBits s).1,(nextBits s).2,lowMore hb s.pos 0] at c
  exact c

theorem shiftedCol (s : Schedule hb x r) (t : Schedule hb (b*x) q) :
    pair hb (atTime b (b*x) q) 1=b-1 ∧ down hb (b*x) 2 q=1 ∧
    ((high hb x 1=0 ∧ high hb x 2=b-1 ∧ up hb (b*x) 2 q=0) ∨
     (high hb x 1=1 ∧ high hb x 2=0 ∧ up hb (b*x) 2 q=1)) := by
  have len := nonempty hb s.pos
  have e := secondCol t (by rw [widthTimes hb s.pos]; omega)
  rw [highMore hb s.pos,highMore hb s.pos,zeroLast hb s.pos] at e
  unfold Col at e
  omega

theorem atLeastTwo (s : Schedule hb x r) (t : Schedule hb (b*x) q) :
    1<width hb x := by
  have z := shiftedCol s t
  apply Classical.byContradiction
  intro h
  have zz (i : Nat) (a : 0<i) : high hb x i=0 := by
    unfold high atPos
    rw [List.getElem?_eq_none (by rw [List.length_reverse]; unfold width at h; omega)]
    rfl
  rw [zz 1 (by omega),zz 2 (by omega)] at z
  omega

theorem choices (s : Schedule hb x r) (t : Schedule hb (b*x) q) :
    low hb x 0=0 ∨
    (low hb x 0=b-1 ∧ high hb x 1=0) ∨
    (low hb x 0=1 ∧ high hb x 1=1 ∧ pair hb (atTime b x r) 1=b) := by
  have a := secondCol s (atLeastTwo s t)
  have c := shiftedCol s t
  unfold Col at a
  omega

end Shift
