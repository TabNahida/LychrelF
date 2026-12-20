import Ordinary

/-! Exact ordinary decimal addition. Both summands have the same width
    as lists, even if the reversal has leading zeros. -/
namespace FourPhase
open Coded

abbrev Decimal := Word 10
def dec (n : Nat) : Decimal := digits (b:=10) (by decide) n
def next (n : Nat) := n + Ordinary.rev 10 n

def atPos (w : Decimal) (j : Nat) := (w[j]?.map Fin.val).getD 0

theorem small (w : Decimal) (j : Nat) : atPos w j < 10 := by
  unfold atPos
  cases w[j]? with
  | none => decide
  | some d => exact d.isLt

theorem reflected (w : Decimal) {j : Nat} (h : j < w.length) :
    atPos w.reverse j = atPos w (w.length-1-j) := by
  simp only [atPos,List.getElem?_reverse h]

theorem split (w : Decimal) (j : Nat) :
    fromLow (w.drop j) = atPos w j + 10 * fromLow (w.drop (j+1)) := by
  unfold atPos
  rw [← List.head?_drop,← List.drop_drop]
  cases w.drop j <;> simp [fromLow]

def carry (w : Decimal) : Nat → Nat
  | 0 => 0
  | j+1 => (atPos w j + atPos w.reverse j + carry w j)/10

theorem bit_bound (w : Decimal) (j : Nat) : carry w j ≤ 1 := by
  induction j with
  | zero => simp [carry]
  | succ j ih =>
    have := small w j
    have := small w.reverse j
    rw [carry]
    omega

theorem tail_eq (n j : Nat) :
    fromLow ((dec n).drop j) + fromLow ((dec n).reverse.drop j) + carry (dec n) j =
      fromLow ((dec (next n)).drop j) := by
  induction j with
  | zero =>
    have normal (m : Nat) : fromLow (dec m) = m :=
      (EndpointGrowth.standard_form (b:=10) (by decide) m).1
    simp only [List.drop_zero,carry,Nat.add_zero,normal]
    rw [next,Ordinary.reversal (by decide)]
    rfl
  | succ j ih =>
    rw [split _ j,split _ j,split _ j] at ih
    have := small (dec (next n)) j
    rw [carry]
    omega

theorem column (n j : Nat) :
    atPos (dec n) j + atPos (dec n).reverse j + carry (dec n) j =
      10 * carry (dec n) (j+1) + atPos (dec (next n)) j := by
  have a := tail_eq n j
  have b := tail_eq n (j+1)
  rw [split _ j,split _ j,split _ j] at a
  omega

theorem terminal (n : Nat) {δ : Nat} (b : δ ≤ 1)
    (h : (dec (next n)).length = (dec n).length+δ)
    (pos : 0 < atPos (dec (next n)).reverse 0) :
    carry (dec n) (dec n).length = δ ∧
      (δ = 1 → atPos (dec (next n)).reverse 0 = 1) := by
  have a := tail_eq n (dec n).length
  rw [List.drop_eq_nil_of_le (Nat.le_refl _),List.drop_eq_nil_of_le (by simp)] at a
  simp only [fromLow,Nat.zero_add] at a
  by_cases no : δ = 0
  · rw [List.drop_eq_nil_of_le (by omega),fromLow] at a
    omega
  · rw [split,List.drop_eq_nil_of_le (by omega),fromLow] at a
    have e := reflected (dec (next n)) (j:=0) (by omega)
    rw [show (dec (next n)).length - 1 - 0 = (dec n).length by omega] at e
    have := bit_bound (dec n) (dec n).length
    omega

#print axioms FourPhase.column
#print axioms FourPhase.terminal
end FourPhase
