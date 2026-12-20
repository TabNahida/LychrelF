import Ordinary

/-! Exact column equations for ordinary reverse-and-add in any base.
Digits are indexed from zero. Both views have zero padding after their
common length, even when reversal as a number drops leading zeros. -/
namespace PairRule
open Coded
variable {b : Nat}

def digit (w : Word b) (i : Nat) := (w[i]?.map Fin.val).getD 0

theorem small (hb : 1 < b) (w : Word b) (i : Nat) : digit w i < b := by
  unfold digit
  cases w[i]? with
  | none => exact Nat.zero_lt_of_lt hb
  | some x => exact x.isLt

theorem reflect (w : Word b) {i : Nat} (h : i < w.length) :
    digit w.reverse i = digit w (w.length-1-i) := by
  simp only [digit,List.getElem?_reverse h]

theorem pad (w : Word b) {j : Nat} (h : w.length ≤ j) : digit w j = 0 := by
  simp [digit,List.getElem?_eq_none h]

theorem split (w : Word b) (j : Nat) :
    fromLow (w.drop j) = digit w j + b * fromLow (w.drop (j+1)) := by
  unfold digit
  rw [← List.head?_drop,← List.drop_drop]
  cases w.drop j <;> simp [fromLow]

def next (b n : Nat) := n + Ordinary.rev b n

variable (hb : 1 < b)
def x (n : Nat) := digit (digits hb n)
def y (n : Nat) := digit (digits hb n).reverse
def q (n j : Nat) := x hb n j + y hb n j
def len (n : Nat) := (digits hb n).length
def carry (n : Nat) : Nat → Nat
  | 0 => 0
  | j+1 => (q hb n j + carry n j)/b
def high (n j : Nat) := carry hb n (len hb n-j)

theorem low_small (n j : Nat) : x hb n j < b := small hb _ _
theorem high_small (n j : Nat) : y hb n j < b := small hb _ _
theorem lead {n : Nat} (p : 0 < n) : 0 < y hb n 0 := by
  have h (w : Word b) : digit w 0 = Coded.lead w := by cases w <;> rfl
  unfold y; rw [h]; exact (EndpointGrowth.standard_form hb n).2 p

theorem bit (n j : Nat) : carry hb n j ≤ 1 := by
  induction j with
  | zero => simp [carry]
  | succ j ih =>
    have a := low_small hb n j
    have c := high_small hb n j
    rw [carry]
    apply Nat.le_of_lt_succ
    apply (Nat.div_lt_iff_lt_mul (by omega : 0 < b)).mpr
    unfold q; omega

theorem same_quot {u v w z : Nat} (h : u < b) (k : v < b) (e : u+b*w=v+b*z) :
    w=z ∧ u=v := by
  have r := congrArg (·/b) e
  simp only [Nat.add_mul_div_left _ _ (by omega : 0 < b),Nat.div_eq_of_lt h,Nat.div_eq_of_lt k] at r
  have a : w=z := by omega
  rw [a] at e
  exact ⟨a,by omega⟩

theorem tails (n j : Nat) :
    fromLow ((digits hb n).drop j) + fromLow ((digits hb n).reverse.drop j) + carry hb n j =
      fromLow ((digits hb (next b n)).drop j) := by
  induction j with
  | zero =>
    have normal (m : Nat) : fromLow (digits hb m) = m := (EndpointGrowth.standard_form hb m).1
    simp only [List.drop_zero,carry,Nat.add_zero,normal]
    rw [next,Ordinary.reversal hb]; rfl
  | succ j ih =>
    rw [split _ j,split _ j,split _ j] at ih
    let v := q hb n j + carry hb n j
    have low : v%b < b := Nat.mod_lt _ (by omega)
    have mod := Nat.mod_add_div v b
    rw [carry]
    refine (same_quot low (low_small hb (next b n) j) ?_).1
    rw [Nat.mul_add,Nat.mul_add]
    unfold v q x y at *
    omega

theorem column (n j : Nat) :
    q hb n j + carry hb n j = b * carry hb n (j+1) + x hb (next b n) j := by
  have a := tails hb n j
  have c := congrArg (b*·) (tails hb n (j+1))
  rw [split _ j,split _ j,split _ j] at a
  simp only [Nat.mul_add] at c
  unfold q x y
  omega

def Pal (b n : Nat) := n = Ordinary.rev b n
theorem pal_iff (n : Nat) : Pal b n ↔ x hb n = y hb n := by
  rw [Pal,Ordinary.palindrome hb]
  constructor
  · intro h; unfold x y; rw [←h]
  · intro h
    apply List.ext_getElem
    · simp
    intro i a c
    have t := congrFun h i
    unfold x y digit at t
    rw [List.getElem?_eq_getElem a,List.getElem?_eq_getElem c] at t
    exact Fin.ext t

#print axioms PairRule.tails
#print axioms PairRule.column
#print axioms PairRule.pal_iff
end PairRule
