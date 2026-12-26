import MaximumDelay

/-! Read the columns of u + (b^g - 1 - rev u) + 1, keeping the
complement in exactly g places. Carries start at one. -/
namespace Maximum.Aux
open Coded
open Middle (width low high atPos)
variable {b : Nat} (hb : 1 < b)

def digitsInv (u : Nat) := (digits hb u).reverse.map Maximum.flip

def carry (u : Nat) : Nat → Nat
  | 0 => 1
  | i+1 => (low hb u i + atPos (digitsInv hb u) i + carry u i)/b

theorem inv (u : Nat) {i : Nat} (fit : i < width hb u) :
    atPos (digitsInv hb u) i + high hb u i = b-1 := by
  have h : i < (digits hb u).reverse.length := by simpa [width] using fit
  simp only [digitsInv,high,atPos,List.getElem?_map,List.getElem?_eq_getElem h,
    Option.map_some,Option.getD_some,flip]
  omega

theorem bit (u i : Nat) : carry hb u i ≤ 1 := by
  induction i with
  | zero => simp [carry]
  | succ i ih =>
    have a : low hb u i < b := Middle.small hb _ _
    have c := Middle.small hb (digitsInv hb u) i
    rw [carry]
    have e : (low hb u i + atPos (digitsInv hb u) i + carry hb u i) / b < 2 := by
      apply (Nat.div_lt_iff_lt_mul (show 0 < b by omega)).mpr
      omega
    omega

theorem tails (u i : Nat) :
    fromLow ((digits hb u).drop i) + fromLow ((digitsInv hb u).drop i) +
      carry hb u i = fromLow ((digits hb (advance hb u)).drop i) := by
  induction i with
  | zero =>
    simp only [List.drop_zero,carry,(EndpointGrowth.standard_form hb u).1,
      (EndpointGrowth.standard_form hb (advance hb u)).1]
    rfl
  | succ i ih =>
    let x := digits hb u
    let y := digitsInv hb u
    let z := digits hb (advance hb u)
    let rest := fromLow (x.drop (i+1)) + fromLow (y.drop (i+1))
    let s := atPos x i + atPos y i + carry hb u i
    rw [Middle.split _ i,Middle.split _ i,Middle.split _ i] at ih
    have eq : s + b * rest = atPos z i + b * fromLow (z.drop (i+1)) := by
      unfold rest s x y z
      rw [Nat.mul_add]
      omega
    have e := congrArg (· / b) eq
    simp only [Nat.add_mul_div_left _ _ (show 0 < b by omega),
      Nat.div_eq_of_lt (Middle.small hb z i),Nat.zero_add] at e
    rw [Nat.add_comm]
    exact e

theorem column (u : Nat) {i : Nat} (fit : i < width hb u) :
    low hb u i + (b-1) + carry hb u i =
      b*carry hb u (i+1) + low hb (advance hb u) i + high hb u i := by
  have h := tails hb u i
  have k := tails hb u (i+1)
  rw [Middle.split _ i,Middle.split _ i,Middle.split _ i,k.symm,Nat.mul_add,Nat.mul_add] at h
  have e := inv hb u fit
  unfold low
  omega

theorem terminal (u : Nat) :
    width hb (advance hb u) = width hb u + carry hb u (width hb u) ∧
    (carry hb u (width hb u) = 1 → high hb (advance hb u) 0 = 1) := by
  let g := width hb u
  let v := advance hb u
  have up : width hb u ≤ width hb v := by
    apply Middle.length_limit
    have := Middle.within hb v
    unfold v advance at *
    omega
  have limit : width hb v ≤ g+1 := by
    apply Middle.length_limit
    have := formula hb u
    have small : u < b^g := Middle.within hb u
    have aux := Nat.mul_le_mul_left (b ^ g) (show 2 ≤ b by omega)
    rw [Nat.pow_succ]
    change v + _ = u + b^g at this
    omega
  have a := tails hb u g
  have size : (digitsInv hb u).length = g := by simp [g,width,digitsInv]
  rw [List.drop_eq_nil_of_le (show (digits hb u).length ≤ g from Nat.le_refl _),
    List.drop_eq_nil_of_le (show (digitsInv hb u).length ≤ g by omega)] at a
  simp only [fromLow,Nat.zero_add] at a
  change carry hb u g = fromLow ((digits hb v).drop g) at a
  change width hb v = g+carry hb u g ∧ (carry hb u g = 1 → high hb v 0 = 1)
  change g ≤ width hb v at up
  by_cases h : width hb v = g
  · rw [List.drop_eq_nil_of_le (by change width hb v ≤ g; omega),fromLow] at a
    omega
  rw [Middle.split,List.drop_eq_nil_of_le (by change width hb v ≤ g+1; omega),
    fromLow,Nat.mul_zero,Nat.add_zero] at a
  have e := Middle.reflected (digits hb v) (j:=0) (by change 0 < width hb v; omega)
  rw [show (digits hb v).length-1-0 = g by change width hb v-1-0 = g; omega] at e
  have pos := Middle.leading hb (n:=v) (by unfold v advance; omega)
  have := bit hb u g
  unfold high at *
  omega

def right (u i : Nat) := carry hb u (width hb u-i)

theorem columns {u i : Nat} (fit : i < width hb u)
    (pal : advance hb u = Ordinary.rev b (advance hb u)) :
    high hb u i + (b-1) + right hb u (i+1) =
      b*right hb u i + low hb (advance hb u) (i+right hb u 0) + low hb u i := by
  let j := width hb u - 1 - i
  have m := (terminal hb u).1
  have ij : i+j+1 = width hb u := by unfold j; omega
  have e := column hb u (i:=j) (by omega)
  have v := (Ordinary.palindrome hb _).mp pal
  have eq : low hb (advance hb u) (i+right hb u 0) = low hb (advance hb u) j := by
    unfold low right
    rw [Nat.sub_zero, v, Middle.reflected _ (by change _ < width hb (advance hb u); omega)]
    rw [show (digits hb (advance hb u)).length-1-(i+carry hb u (width hb u)) = j by
      change width hb (advance hb u)-1-_ = j; omega]
    exact congrArg (fun w => atPos w j) v
  have x : high hb u i = low hb u j := Middle.reflected _ fit
  have y : high hb u j = low hb u i := by
    unfold high low
    rw [Middle.reflected _ (by change j < width hb u; omega)]
    rw [show (digits hb u).length-1-j = i by change width hb u-1-j=i; omega]
  rw [x,eq]
  rw [y] at e
  unfold right
  rw [show width hb u-(i+1) = j by omega,show width hb u-i = j+1 by omega]
  exact e

end Maximum.Aux
