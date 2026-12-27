import ShiftCensus

/-! A radix-free test. The same delay producing two successive shifts
forces the base and the delay. The same holds for one successful shift
from a multiple of b². -/
namespace Shift
open Middle PowerRoots
set_option maxHeartbeats 1800000
variable {b m x y a f c d p q r : Nat} {hb : 1 < b}

theorem Pre.small (z : Pre b m x y a f c d)
    (few : x ≤ 1) (no : f=0) (lt : m<b) : a=0 ∧ y<2*m := by
  induction z with
  | beginAt => omega
  | @more m x s a f c d i j k l u v prev col ih =>
    obtain ⟨a0,e⟩ := ih few (by omega) (by omega)
    unfold Col at col
    omega

theorem firstPair (s : Schedule hb x r) :
    b = 2^r*(1+low hb x 0) + code (up hb x 1) r ∧
    code (up hb x 1) r < 2^r ∧
    code (down hb x 1) r = 0 ∧ high hb x 1 ≤ 1 := by
  have a : code (up hb x 0) r=0 := codeZero s.earlier
  have f : code (down hb x 0) r=0 := codeZero (by intros; rfl)
  have h := history s (nonempty hb s.pos) (Nat.le_refl r)
  rw [a,f,s.first,Nat.zero_add] at h
  have z := (h.stuck rfl).1 rfl
  have lim := h.bounds
  have co := col hb (n:=atTime b x r) (j:=0) (by rw [s.widths _ (by omega)]; exact nonempty hb s.pos)
  rw [s.last,s.hit,highMore hb s.pos,zeroLast hb s.pos,Nat.zero_add,
    show lower hb (atTime b x r) 0=0 from rfl] at co
  unfold Col at co
  have l := h.total
  rw [z,Nat.add_zero,Nat.mul_zero,Nat.add_zero,Nat.add_zero] at l
  omega

theorem bounds (s : Schedule hb x r) (end0 : low hb x 0=0) :
    2^r≤b ∧ b<2^(r+1) := by
  have q := firstPair s
  rw [end0,Nat.add_zero,Nat.mul_one] at q
  rw [Nat.pow_succ]
  omega

theorem forced (s : Schedule hb x r) (end0 : low hb x 0=0) (end1 : low hb x 1=0) :
    2^r=b := by
  obtain ⟨eq,lt,no,one⟩ := firstPair s
  rw [end0,Nat.add_zero,Nat.mul_one] at eq
  have len : 1 < width hb x := by
    have e := firstLast hb s.pos
    rw [s.first] at e
    by_cases u : width hb x=1
    · rw [u,lowMore hb s.pos 0,end0] at e; omega
    · have := nonempty hb s.pos
      omega
  have h := history s len (Nat.le_refl r)
  by_cases a : 2^r < b
  · have := (h.small (by omega) no a).1; omega
  omega

theorem equalDelay (s : Schedule hb x r) (t : Schedule hb (b*x) r) :
    2^r=b := by
  have le := (bounds t (zeroLast hb s.pos)).2
  have h := (firstPair s).1
  rw [Nat.pow_succ] at le
  have e : low hb x 0=0 := by
    by_cases z : 2≤1+low hb x 0
    · have := Nat.mul_le_mul_left (2^r) z; omega
    omega
  exact forced t (zeroLast hb s.pos) ((lowMore hb s.pos 0).trans e)

theorem detect (hb : 1 < b) (pos : 0 < x)
    (a : Ordinary.orbit b x (r+1)=b*x)
    (c : Ordinary.orbit b (b*x) (r+1)=b*(b*x)) :
    2^r=b ∧ Coded.Lychrel hb x := by
  have p := equalDelay (schedule hb pos a) (schedule hb (Nat.mul_pos (by omega) pos) c)
  refine ⟨p,?_⟩
  cases r with
  | zero => simp at p; omega
  | succ r => exact certificate hb p pos a

theorem multiple (hb : 1 < b) (pos : 0 < x) (div : b^2 ∣ x)
    (a : Ordinary.orbit b x (r+1)=b*x) :
    2^r=b ∧ Coded.Lychrel hb x := by
  obtain ⟨y,rfl⟩ := div
  rw [Nat.pow_two,Nat.mul_assoc] at pos a ⊢
  have py : 0 < y := by cases y <;> simp_all
  have z := Nat.mul_pos (show 0<b by omega) py
  have p := forced (schedule hb pos a) (zeroLast hb z)
    ((lowMore hb z 0).trans (zeroLast hb py))
  refine ⟨p,?_⟩
  cases r with
  | zero => simp at p; omega
  | succ r => exact certificate hb p pos a

end Shift
