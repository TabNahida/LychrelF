import Ordinary

/-!
Columns, terminal carry and width for ordinary reverse-and-add. The
finite-word argument extends the base-ten column argument from
docs/verified/appendix-decimal to a variable radix.
-/
namespace Middle
open Coded

variable {b : Nat}

def atPos (w : Word b) (j : Nat) := (w[j]?.map Fin.val).getD 0

theorem small (hb : 1 < b) (w : Word b) (j : Nat) : atPos w j < b := by
  unfold atPos
  cases w[j]? with
  | none => change 0 < b; omega
  | some d => exact d.isLt

theorem reflected (w : Word b) {j : Nat} (h : j < w.length) :
    atPos w.reverse j = atPos w (w.length-1-j) := by
  simp only [atPos,List.getElem?_reverse h]

theorem split (w : Word b) (j : Nat) :
    fromLow (w.drop j) = atPos w j + b * fromLow (w.drop (j+1)) := by
  unfold atPos
  rw [← List.head?_drop,← List.drop_drop]
  cases w.drop j <;> simp [fromLow]

def carry (w : Word b) : Nat → Nat
  | 0 => 0
  | j+1 => (atPos w j + atPos w.reverse j + carry w j)/b

theorem bit_bound (hb : 1 < b) (w : Word b) (j : Nat) : carry w j ≤ 1 := by
  induction j with
  | zero => simp [carry]
  | succ j ih =>
    have := small hb w j
    have := small hb w.reverse j
    rw [carry]
    have e : (atPos w j + atPos w.reverse j + carry w j) / b < 2 := by
      apply (Nat.div_lt_iff_lt_mul (show 0 < b by omega)).mpr
      omega
    omega

def next (b n : Nat) := n + Ordinary.rev b n
variable (hb : 1 < b)

theorem tail_eq (n j : Nat) :
    fromLow ((digits hb n).drop j) + fromLow ((digits hb n).reverse.drop j) +
      carry (digits hb n) j = fromLow ((digits hb (next b n)).drop j) := by
  induction j with
  | zero =>
    have normal (m : Nat) : fromLow (digits hb m) = m :=
      (EndpointGrowth.standard_form hb m).1
    simp only [List.drop_zero,carry,Nat.add_zero,normal]
    rw [next,Ordinary.reversal hb]
    rfl
  | succ j ih =>
    let w := digits hb n
    let v := digits hb (next b n)
    let rest := fromLow (w.drop (j+1)) + fromLow (w.reverse.drop (j+1))
    let s := atPos w j + atPos w.reverse j + carry w j
    rw [split _ j,split _ j,split _ j] at ih
    have eq : s + b * rest = atPos v j + b * fromLow (v.drop (j+1)) := by
      unfold rest s w v
      rw [Nat.mul_add]
      omega
    have e := congrArg (· / b) eq
    simp only [Nat.add_mul_div_left _ _ (show 0 < b by omega),
      Nat.div_eq_of_lt (small hb v j),Nat.zero_add] at e
    rw [Nat.add_comm]
    exact e

theorem column (n j : Nat) :
    atPos (digits hb n) j + atPos (digits hb n).reverse j + carry (digits hb n) j =
      b * carry (digits hb n) (j+1) + atPos (digits hb (next b n)) j := by
  have a := tail_eq hb n j
  have d := tail_eq hb n (j+1)
  rw [split _ j,split _ j,split _ j,d.symm,Nat.mul_add,Nat.mul_add] at a
  omega

theorem terminal (n : Nat) {δ : Nat} (bit : δ ≤ 1)
    (h : (digits hb (next b n)).length = (digits hb n).length+δ)
    (pos : 0 < atPos (digits hb (next b n)).reverse 0) :
    carry (digits hb n) (digits hb n).length = δ ∧
      (δ = 1 → atPos (digits hb (next b n)).reverse 0 = 1) := by
  have a := tail_eq hb n (digits hb n).length
  rw [List.drop_eq_nil_of_le (Nat.le_refl _),List.drop_eq_nil_of_le (by simp)] at a
  simp only [fromLow,Nat.zero_add] at a
  by_cases no : δ = 0
  · rw [List.drop_eq_nil_of_le (by omega),fromLow] at a
    omega
  · rw [split,List.drop_eq_nil_of_le (by omega),fromLow,Nat.mul_zero] at a
    have e := reflected (digits hb (next b n)) (j:=0) (by omega)
    rw [show (digits hb (next b n)).length - 1 - 0 = (digits hb n).length by omega] at e
    have := bit_bound hb (digits hb n) (digits hb n).length
    omega

def width (n : Nat) := (digits hb n).length
def low (n j : Nat) := atPos (digits hb n) j
def high (n j : Nat) := atPos (digits hb n).reverse j
def lower (n j : Nat) := carry (digits hb n) j
def upper (n j : Nat) := carry (digits hb n) (width hb n-j)
def pair (n j : Nat) := low hb n j + high hb n j

theorem positive {n : Nat} (h : 0 < width hb n) : 0 < n := by
  by_cases z : n = 0
  · simp [width,z,digits] at h
  omega

theorem leading {n : Nat} (h : 0 < n) : 0 < high hb n 0 := by
  have form := (EndpointGrowth.standard_form hb n).2 h
  have a (w : Word b) : atPos w 0 = lead w := by cases w <;> rfl
  rw [high,a]
  exact form

theorem length_limit {k n : Nat} (h : n < b^k) : width hb n ≤ k := by
  induction k generalizing n with
  | zero =>
    rw [Nat.pow_zero] at h
    have : n = 0 := by omega
    simp [width,this,digits]
  | succ k ih =>
    by_cases z : n = 0
    · simp [width,z,digits]
    rw [Nat.pow_succ] at h
    have bound := ih ((Nat.div_lt_iff_lt_mul (show 0 < b by omega)).mpr h)
    unfold width
    rw [digits,dite_eq_right z,List.length_cons]
    exact Nat.succ_le_succ bound

theorem within (n : Nat) : n < b^width hb n := by
  have normal : value (digits hb n).reverse = n := by
    rw [value,List.reverse_reverse]
    exact (EndpointGrowth.standard_form hb n).1
  have a := EndpointGrowth.word_bound hb (digits hb n).reverse
  rw [normal,List.length_reverse] at a
  exact a

theorem length_step (n : Nat) :
    width hb n ≤ width hb (next b n) ∧ width hb (next b n) ≤ width hb n+1 := by
  constructor
  · apply length_limit
    have := within hb (next b n)
    unfold next at *
    omega
  · apply length_limit
    have h : Ordinary.rev b n < b^width hb n := by
      rw [Ordinary.reversal hb]
      exact EndpointGrowth.word_bound hb _
    have := within hb n
    have aux := Nat.mul_le_mul_left (b ^ width hb n) (show 2 ≤ b by omega)
    rw [Nat.pow_succ,next]
    omega

theorem grows (n : Nat) (pos : 0 < n) :
    width hb (next b n) = width hb n + upper hb n 0 ∧
      (upper hb n 0 = 1 → high hb (next b n) 0 = 1) := by
  have := length_step hb n
  have ht := terminal hb n (δ:=width hb (next b n)-width hb n) (by omega)
    (by change width hb (next b n) = width hb n + _; omega)
    (leading hb (n:=next b n) (by unfold next; omega))
  unfold upper
  rw [Nat.sub_zero,show width hb n = (digits hb n).length from rfl,ht.1]
  exact ⟨by change width hb (next b n) = width hb n + (width hb (next b n) - width hb n); omega,ht.2⟩

theorem high_column (n j : Nat) (lt : j < width hb n) :
    pair hb n j + upper hb n (j+1) =
      b*upper hb n j + high hb (next b n) (j+upper hb n 0) := by
  have m := (grows hb n (positive hb (by omega))).1
  let a := width hb n-1-j
  have eq := column hb n a
  have ax : a+j+1 = width hb n := by unfold a; omega
  have hit : j+upper hb n 0 < (digits hb (next b n)).length := by
    change _ < width hb (next b n); omega
  have valid : a < (digits hb n).length := by change _ < width hb n; omega
  rw [reflected _ valid, show (digits hb n).length-1-a = j by change width hb n-1-a = j; omega] at eq
  unfold pair low high
  rw [reflected _ lt,reflected _ hit]
  rw [show (digits hb (next b n)).length-1-(j+upper hb n 0) = a by
    change width hb (next b n)-1-(j+upper hb n 0) = a; omega]
  unfold upper
  rw [show width hb n-(j+1) = a by omega,show width hb n-j = a+1 by omega,
      Nat.add_comm (atPos (digits hb n) j)]
  exact eq

end Middle
