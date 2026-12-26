import MarkerPattern

/-!
For any base and horizon the following pattern witnesses avoidance
including time zero. A separate counting theorem bounds the number of
words without a witness. A leading-digit restriction and the digit
multiplicities are handled in the accompanying counting argument.
-/
namespace Marker
open Ordinary (orbit rev)
open Pattern (trace)
variable {b t n : Nat}

def rate (b : Nat) := (b-1).log2+1

def length (b t : Nat) :=
  let r := rate b
  if b < 5 then t+2 else (6*r+(r+2)*t-8)/(2*r)+1

def span (b t : Nat) := if b = 2 then 3*t+4 else length b t+3

def pattern (b t : Nat) := if b = 2 then Pattern.binary t else Pattern.run b (length b t)

theorem parameters (h : 5 ≤ b) (t : Nat) :
    2 ≤ rate b ∧ 2^(rate b-1) < b ∧
      6*rate b+(rate b+2)*t < 2*rate b*length b t+8 := by
  have n := Nat.lt_log2_self (n:=b-1)
  have r : 2 ≤ rate b := by
    by_cases v : 2 ≤ (b-1).log2
    · unfold rate; omega
    have := Nat.pow_le_pow_right (by decide : 0 < 2) (show (b-1).log2+1 ≤ 2 by omega)
    omega
  have k := Nat.log2_self_le (n:=b-1) (by omega)
  refine ⟨r,?_,?_⟩
  · rw [rate,Nat.add_sub_cancel]; omega
  simp only [length,ite_eq_right (by omega : ¬b < 5)]
  let a := 6*rate b+(rate b+2)*t-8
  have d : 0 < 2*rate b := by omega
  have e := (Nat.div_lt_iff_lt_mul d).mp (show a/(2*rate b) < a/(2*rate b)+1 by omega)
  rw [Nat.mul_comm _ (2*rate b)] at e
  unfold a at e
  omega

theorem separated (hb : 1 < b) (t : Nat) :
    Count.Separate (span b t) (pattern b t) := by
  by_cases two : b = 2
  · simpa only [pattern,span,ite_eq_left two] using Pattern.binary_separate t
  simpa only [pattern,span,ite_eq_right two] using Pattern.run_separate hb (length b t)

theorem sound (hb : 1 < b) {i : Nat}
    (h : Count.hits (span b t) (pattern b t) ((trace hb n).drop i))
    (j : Nat) (le : j ≤ t) : orbit b n j ≠ rev b (orbit b n j) := by
  by_cases two : b = 2
  · subst b
    simp only [span,pattern] at h
    exact Pattern.binary_sound h j le
  simp only [span,pattern,ite_eq_right two] at h
  obtain ⟨s,u,p⟩ := Pattern.run_sound hb h
  by_cases z : j = 0
  · subst j; exact p
  by_cases large : 5 ≤ b
  · obtain ⟨r,d,ok⟩ := parameters large t
    exact accelerated hb large s u r d ok j (by omega) le
  exact basic hb (by omega) s u (t:=t) (by simp [length,show b < 5 by omega]) j (by omega) le

theorem sliding (A : List Nat) (hb : 1 < b) (t i : Nat) :
    (A.length ^ span b t)^i * Count.avoid A (span b t) (pattern b t) (span b t-1+i) ≤
    A.length^(span b t-1+i) * (A.length^span b t -
      Count.block A (span b t) (pattern b t))^i :=
  Count.sliding A _ (by unfold span; split <;> omega) (separated hb t) i

#print axioms Marker.parameters
#print axioms Marker.sound
#print axioms Marker.sliding
end Marker
