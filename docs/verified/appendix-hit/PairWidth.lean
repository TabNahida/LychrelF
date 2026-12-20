import PairColumn

/-! A final high carry increases the canonical length by one.
A single high-column identity also covers the padded positions. -/
namespace PairRule
open Coded
variable {b : Nat} (hb : 1 < b)

theorem mono {m n : Nat} (le : m ≤ n) : len hb m ≤ len hb n := by
  unfold len; rw [← Ordinary.width_eq,← Ordinary.width_eq]
  induction n using Nat.strongRecOn generalizing m with
  | ind n ih =>
    by_cases h : m=0
    · rw [h,Ordinary.width,dite_eq_right (by omega)]; omega
    have expand (a : Nat) (p : 0 < a) :
        Ordinary.width b a = Ordinary.width b (a/b) + 1 := by
      rw [Ordinary.width,dite_eq_left ⟨hb,p⟩]
    rw [expand m (by omega),expand n (by omega)]
    exact Nat.succ_le_succ (ih (n/b) (Nat.div_lt_self (by omega) hb) (Nat.div_le_div_right le))

theorem cap {m k : Nat} (h : m < b^k) : len hb m ≤ k := by
  unfold len; rw [← Ordinary.width_eq]
  induction k generalizing m with
  | zero =>
    rw [Nat.pow_zero] at h
    rw [Ordinary.width,dite_eq_right (by omega)]
    exact Nat.le_refl _
  | succ k ih =>
    rw [Ordinary.width]
    split
    · rw [Nat.pow_succ] at h
      exact Nat.succ_le_succ (ih ((Nat.div_lt_iff_lt_mul (by omega : 0 < b)).mpr h))
    · omega

def growth (n : Nat) := len hb (next b n) - len hb n

theorem sizes (n : Nat) : growth hb n ≤ 1 ∧
    len hb (next b n) = len hb n + growth hb n := by
  have g := mono hb (m:=n) (n:=next b n) (by unfold next; omega)
  have h : len hb (next b n) ≤ len hb n + 1 := by
    apply cap
    have v : n < b^(len hb n) := by
      have a := EndpointGrowth.word_bound hb (digits hb n).reverse
      rw [value,List.reverse_reverse,List.length_reverse,(EndpointGrowth.standard_form hb n).1] at a
      exact a
    have w : Ordinary.rev b n < b^(len hb n) := by
      rw [Ordinary.reversal hb]
      exact EndpointGrowth.word_bound hb _
    rw [Nat.pow_succ]; unfold next
    have e := Nat.mul_le_mul_left (b^(len hb n)) (show 2 ≤ b from hb)
    omega
  unfold growth; omega

theorem start {n : Nat} (p : 0 < n) :
    high hb n 0 = growth hb n ∧
    (growth hb n = 1 → y hb (next b n) 0 = 1) := by
  have a := tails hb n (len hb n)
  rw [List.drop_eq_nil_of_le (show (digits hb n).length ≤ len hb n from Nat.le_refl _),
      List.drop_eq_nil_of_le (by simp [len])] at a
  simp only [fromLow,Nat.zero_add] at a
  unfold high; rw [Nat.sub_zero]
  have size := sizes hb n
  have e : (digits hb (next b n)).length = len hb n + growth hb n := size.2
  by_cases h : growth hb n=0
  · rw [List.drop_eq_nil_of_le (by omega),fromLow] at a
    omega
  · rw [split,List.drop_eq_nil_of_le (by omega),fromLow,Nat.mul_zero] at a
    have r := reflect (digits hb (next b n)) (i:=0) (by omega)
    rw [show (digits hb (next b n)).length-1-0=len hb n by omega] at r
    have z := bit hb n (len hb n)
    have l : 0 < y hb (next b n) 0 := lead hb (by unfold next; omega)
    unfold y at *
    omega

theorem other (n j : Nat) :
    q hb n j + high hb n (j+1) =
      b * high hb n j + y hb (next b n) (j+growth hb n) := by
  have a := (sizes hb n).2
  by_cases p : j < len hb n
  · unfold q x y high len at *
    rw [reflect _ p,reflect _ (by omega)]
    let z := (digits hb n).length-1-j
    have g := column hb n z
    have d : z+j+1=(digits hb n).length := by unfold z; omega
    unfold q x y at g
    rw [reflect _ (by omega),show (digits hb n).length-1-z=j by omega] at g
    rw [show (digits hb (next b n)).length-1-(j+growth hb n)=z by omega,
        show (digits hb n).length-(j+1)=z by omega,show (digits hb n).length-j=z+1 by omega,
        Nat.add_comm (digit (digits hb n) j)]
    exact g
  · unfold high
    rw [show len hb n-j=0 by omega,show len hb n-(j+1)=0 by omega]
    unfold q x y
    have e : (digits hb n).length ≤ j := Nat.le_of_not_lt p
    have z : (digits hb (next b n)).length ≤ j+growth hb n := by unfold len at *; omega
    rw [pad _ e,pad _ (by rw [List.length_reverse]; exact e),
        pad _ (by rw [List.length_reverse]; exact z),carry,Nat.mul_zero]

#print axioms PairRule.sizes
#print axioms PairRule.start
#print axioms PairRule.other
end PairRule
