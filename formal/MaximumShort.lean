import Nines
import Repdigits

/-!
The first positive palindrome from exactly two maximal digits in
every base at least four. The terminal middle digit need not vanish.
-/
namespace Maximum
open Ordinary Coded PowerBases Repdigits

variable {b r t : Nat} {hb : 1 < b}

def ending (b t : Nat) := [2*t-1,b-1,2*b-4*t,b-1,2*t-1]

theorem finish (pos : 0 < t) (lo : 2*t ≤ b) (hi : b < 4*t) :
    segment hb (read b (short b t)) 1 (read b (ending b t)) := by
  apply single
  · simp [short,PowerAncestors.canonical,allowed]; omega
  · simp [short]; omega
  · simp [short,ending,PowerBases.read]
    apply Int.ofNat_inj.mp
    simp only [Int.natCast_add, Int.natCast_mul, Int.natCast_pow]
    repeat rw [Int.ofNat_sub (by omega)]
    try simp only [Int.natCast_mul]
    grind

theorem climb (pos : 0 < t) (fit : 2*(t*2^r) ≤ b) :
    segment hb (read b (short b t)) r (read b (short b (t*2^r))) := by
  induction r generalizing t with
  | zero => simpa using empty hb (read b (short b t))
  | succ r ih =>
    have scale : t*2^(r+1) = 2*t*2^r := by rw [Nat.pow_succ]; ac_rfl
    rw [scale] at fit ⊢
    have := Nat.mul_le_mul_left (2*t) (Nat.two_pow_pos r)
    rw [Nat.add_comm r 1]
    exact (short_step pos (by omega) (by omega)).join (ih (by omega) fit)

theorem two_maximal (base : 4 ≤ b) : VanLandingham.First b (b^2-1) (b.log2+3) := by
  have hb : 1 < b := by omega
  have a := Nat.log2_self_le (n:=b) (by omega)
  have c := Nat.lt_log2_self (n:=b)
  have p : b.log2 ≠ 0 := by
    intro h
    rw [h] at c
    have f : 2^(0+1) = 2 := by decide
    omega
  obtain ⟨r,h⟩ := Nat.exists_eq_succ_of_ne_zero p
  rw [h,Nat.pow_succ] at a
  rw [h,Nat.pow_succ,Nat.pow_succ] at c
  have low : 2*(1*2^r) ≤ b := by omega
  have high : b < 4*(1*2^r) := by omega
  have pos := Nat.two_pow_pos r
  rw [h,show r.succ+3 = r+3+1 by omega]
  apply first_of_segment (hb:=hb) (y:=read b (ending b (1*2^r)))
  · rw [(maximum hb 1).2.2,show r+3 = 1+(1+(r+1)) by omega]
    exact (first_second (by omega) 0).join ((enter_short base).join
      ((climb (by decide : 0 < 1) low).join (finish (by omega) low high)))
  · exact palindrome_of_word hb (by simp [ending,PowerAncestors.canonical,allowed]; omega) rfl

theorem eight_sharp : VanLandingham.First 8 (8^3-1) (2*3) ∧
    orbit 8 (8^3-1) 6 = 8^6-1 := by
  exact ⟨three_digits (r:=2) (by decide) (by decide),by decide +kernel⟩

#print axioms Maximum.two_maximal
#print axioms Maximum.eight_sharp
end Maximum
