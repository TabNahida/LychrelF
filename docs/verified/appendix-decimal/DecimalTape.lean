import DecimalObstruction

/-! Decimal addition seen from the two ends of words with a growing interior.
  Time runs over the integers so that any periodic family can be repeated.
  A depth j is measured inward from either end, starting at 0.
  No upper bound is imposed on the common boundary depth. -/
namespace FourPhase

structure Tape where
  x : Int → Nat → Nat
  y : Int → Nat → Nat
  c : Int → Nat → Nat
  h : Int → Nat → Nat
  d : Int → Nat
  width : Nat
  digits : ∀ t j, x t j < 10 ∧ y t j < 10
  bits : ∀ t j, c t j ≤ 1 ∧ h t j ≤ 1
  first : ∀ t, c t 0 = 0 ∧ 0 < y t 0
  low : ∀ t j, x t j + y t j + c t j = 10*c t (j+1) + x (t+1) j
  high : ∀ t j, x t j + y t j + h t (j+1) = 10*h t j + y (t+1) (j+h t 0)
  inserted : ∀ t, h t 0 = 1 → y (t+1) 0 = 1
  middle : ∀ t j, width ≤ j → x t j = d t ∧ y t j = d t

namespace Tape
variable (r : Tape) (t : Int)

def bit (t : Int) := r.h t 0
def outer (t : Int) := r.x t 0 + r.y t 0
def growth (t : Int) : Nat → Nat
  | 0 => 0
  | k+1 => r.bit t + growth (t+1) k

structure Cycle (p g : Nat) : Prop where
  pos : 0 < p
  low : ∀ t j, r.x (t+p) j = r.x t j
  high : ∀ t j, r.y (t+p) j = r.y t j
  change : ∀ t, r.growth t p = g

theorem limit : r.d t < 10 := by
  have := (r.middle t r.width (Nat.le_refl _)).1
  have := (r.digits t r.width).1
  omega

def K := r.width + 1

theorem steady {j : Nat} (large : r.K ≤ j) :
    r.c t j = (2*r.d t)/10 ∧ r.h t j = (2*r.d t)/10 ∧
      r.d (t+1) + 9*((2*r.d t)/10) = 2*r.d t := by
  cases j with
  | zero => simp [K] at large
  | succ i =>
    have le : r.width ≤ i := Nat.le_of_succ_le_succ large
    have a := r.low t i
    have z := r.high t (i+1)
    have := r.middle t i le
    have := r.middle (t+1) i le
    have := r.middle t (i+1) (by omega)
    have := r.middle (t+1) (i+1+r.h t 0) (by omega)
    have := r.bits t i
    have := r.bits t (i+1)
    have := r.bits t (i+1+1)
    have := r.limit t
    have := r.limit (t+1)
    have e : r.c t (i+1) = (2*r.d t)/10 ∧ r.h t (i+1) = (2*r.d t)/10 := by omega
    have v := r.low t (i+1)
    have := r.middle (t+1) (i+1) (by omega)
    exact ⟨e.1,e.2,by omega⟩

theorem advance : r.d (t+1) + 9*((2*r.d t)/10) = 2*r.d t :=
  (r.steady t (Nat.le_refl _)).2.2

theorem repeats {p g : Nat} (z : r.Cycle p g) : r.d (t+p) = r.d t := by
  have a := z.low t r.width
  have b := r.middle t r.width (Nat.le_refl _)
  have c := r.middle (t+p) r.width (Nat.le_refl _)
  omega

def value (x : Nat → Nat) : Nat → Nat
  | 0 => 0
  | j+1 => value x j + 10^j * x j

theorem add_value (n : Nat) :
    value (r.x t) n + value (r.y t) n =
      value (r.x (t+1)) n + 10^n * r.c t n := by
  induction n with
  | zero => simp [value,(r.first t).1]
  | succ n ih =>
    have v := congrArg (fun k => 10^n * k) (r.low t n)
    simp only [Nat.mul_add] at v
    simp only [value,Nat.pow_succ,Nat.mul_assoc]
    omega

theorem high_value (n : Nat) : value (r.y t) n < 10^n := by
  induction n with
  | zero => simp [value]
  | succ n ih =>
    have v := Nat.mul_le_mul_left (10^n) (show r.y t n ≤ 9 by have := r.digits t n; omega)
    rw [value,Nat.pow_succ]
    omega

theorem nonextreme {p g : Nat} (z : r.Cycle p g) :
    0 < r.d t ∧ r.d t < 9 := by
  let a := fun s => value (r.x s) r.K
  have per : a (t+p) = a t := by
    have : r.x (t+p) = r.x t := funext (z.low t)
    simp only [a,this]
  have up (s : Int) (h : r.d s = 0) : r.d (s+1) = 0 ∧ a s < a (s+1) := by
    have := r.advance s
    have eq := r.add_value s r.K
    have c : r.c s r.K = 0 := by rw [(r.steady s (Nat.le_refl _)).1,h]
    rw [c,Nat.mul_zero] at eq
    have pos : 0 < value (r.y s) r.K := by
      have p := (r.first s).2
      have aux (n : Nat) : 0 < value (r.y s) (n+1) := by
        induction n with
        | zero => simpa [value] using p
        | succ n ih => rw [value]; omega
      exact aux r.width
    dsimp [a]
    omega
  have down (s : Int) (h : r.d s = 9) : r.d (s+1) = 9 ∧ a (s+1) < a s := by
    have := r.advance s
    have eq := r.add_value s r.K
    have c : r.c s r.K = 1 := by rw [(r.steady s (Nat.le_refl _)).1,h]
    rw [c,Nat.mul_one] at eq
    have := r.high_value s r.K
    dsimp [a]
    omega
  have := z.pos
  have := r.limit t
  constructor
  · apply Classical.byContradiction
    intro h
    have inc (n : Nat) : r.d (t+n) = 0 ∧ a t+n ≤ a (t+n) := by
      induction n with
      | zero => simp; omega
      | succ n ih =>
        have v := up _ ih.1
        rw [Int.natCast_succ,← Int.add_assoc]
        omega
    have := inc p
    omega
  · apply Classical.byContradiction
    intro h
    have dec (n : Nat) : r.d (t+n) = 9 ∧ a (t+n)+n ≤ a t := by
      induction n with
      | zero => simp; omega
      | succ n ih =>
        have v := down _ ih.1
        rw [Int.natCast_succ,← Int.add_assoc]
        omega
    have := dec p
    omega

#print axioms FourPhase.Tape.steady
#print axioms FourPhase.Tape.nonextreme
end Tape
end FourPhase
