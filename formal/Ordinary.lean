import DyadicGrowth

/-!
Arithmetic statements for ordinary reverse-and-add. The definitions of
reversal, orbit and digit count below use only natural number operations.
The conversion lemmas relate them to the word proofs.
-/

namespace Ordinary
open Coded

variable {b : Nat}

/-- Move the least significant digit to the right end of the accumulator. -/
def revAcc (b n r : Nat) : Nat :=
  if _h : 1 < b ∧ 0 < n then revAcc b (n/b) (b*r+n%b) else r
termination_by n
decreasing_by exact Nat.div_lt_self _h.2 _h.1

def rev (b n : Nat) := revAcc b n 0

def orbit (b n : Nat) : Nat → Nat
  | 0 => n
  | t+1 => let x := orbit b n t
           x + rev b x

def width (b n : Nat) : Nat :=
  if _h : 1 < b ∧ 0 < n then width b (n/b) + 1 else 0
termination_by n
decreasing_by exact Nat.div_lt_self _h.2 _h.1

theorem width_eq (hb : 1 < b) (n : Nat) :
    width b n = (digits hb n).length := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases hn : n = 0
    · simp [hn,width,digits]
    rw [width, dite_eq_left ⟨hb, by omega⟩, digits, dite_eq_right hn,
        ih _ (Nat.div_lt_self (by omega) hb), List.length_cons]

theorem accumulator (hb : 1 < b) (n r : Nat) :
    revAcc b n r = r*b^(digits hb n).length + value (digits hb n) := by
  induction n using Nat.strongRecOn generalizing r with
  | ind n ih =>
    by_cases hn : n = 0
    · simp [hn,revAcc,digits,value,fromLow]
    rw [revAcc, dite_eq_left ⟨hb, by omega⟩, digits, dite_eq_right hn,
        ih _ (Nat.div_lt_self (by omega) hb), List.length_cons, Nat.pow_succ]
    have h (a : Fin b) (w : Word b) : value (a :: w) = a.val*b^w.length + value w := by
      simpa [show value [a] = a.val by simp [value,fromLow]] using value_append [a] w
    rw [h]
    grind

theorem reversal (hb : 1 < b) (n : Nat) :
    rev b n = value (digits hb n) := by
  simp [rev,accumulator hb]

theorem orbit_eq (hb : 1 < b) (n t : Nat) :
    orbit b n t = iterate hb n t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [orbit, ih, iterate_sum]
    exact congrArg (iterate hb n t + ·) (reversal hb _)

theorem same_digits (hb : 1 < b) {u v : Word b} (len : u.length = v.length)
    (same : fromLow u = fromLow v) : u = v := by
  induction u generalizing v with
  | nil => simpa using len.symm
  | cons a u ih =>
    cases v with
    | nil => simp at len
    | cons c v =>
      rw [fromLow,fromLow] at same
      have rem := congrArg (· % b) same
      simp only [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt a.isLt,
                 Nat.mod_eq_of_lt c.isLt] at rem
      have rest := congrArg (· / b) same
      simp only [Nat.add_mul_div_left _ _ (show 0 < b by omega),
                 Nat.div_eq_of_lt a.isLt, Nat.div_eq_of_lt c.isLt, Nat.zero_add] at rest
      rw [Fin.ext rem, ih (by simpa using len) rest]

/-- This includes inputs ending in zero. The reversed word may lose
leading zeros as an integer, but the comparison uses equal widths. -/
theorem palindrome (hb : 1 < b) (n : Nat) :
    n = rev b n ↔ digits hb n = (digits hb n).reverse := by
  rw [reversal hb, value]
  have eq := (EndpointGrowth.standard_form hb n).1
  exact ⟨fun h => same_digits hb (by simp) (eq.trans h), fun h => eq.symm.trans (congrArg fromLow h)⟩

theorem equivalence (hb : 1 < b) (n : Nat) :
    Lychrel hb n ↔ 0 < n ∧ ∀ t, orbit b n t ≠ rev b (orbit b n t) := by
  simp only [Lychrel, orbit_eq hb, ne_eq, palindrome hb]

theorem ternary (t : Nat) :
    let x := orbit 3 381698223879930462812214215217 t
    x ≠ rev 3 x :=
  ((equivalence (b := 3) (by decide) _).mp Ternary.shorter).2 t

theorem six_a (t : Nat) :
    let x := orbit 6
      10562406153626495231675202857449647301439333323137209029556334995196586095043624230795 t
    x ≠ rev 6 x :=
  ((equivalence (b := 6) (by decide) _).mp A.seed).2 t

theorem six_b (t : Nat) :
    let x := orbit 6
      381499168900832831713743391075864131317711358731459879216246480879360583174993850316211 t
    x ≠ rev 6 x :=
  ((equivalence (b := 6) (by decide) _).mp B.seed).2 t

/-- Each genuine orbit of a positive integer is strictly increasing. -/
theorem increasing (hb : 1 < b) {n : Nat} (hn : 0 < n) (t : Nat) :
    0 < orbit b n t ∧ orbit b n t < orbit b n (t+1) := by
  induction t with
  | zero =>
    rw [orbit_eq hb,orbit_eq hb]
    exact ⟨hn,EndpointGrowth.increasing hb hn⟩
  | succ t ih =>
    have ht := Nat.lt_trans ih.1 ih.2
    refine ⟨ht,?_⟩
    conv => rhs; rw [orbit]
    rw [reversal hb]
    exact EndpointGrowth.increasing hb ht

theorem growth {i j m : Nat} (hb : 1 < b) (hm : 0 < m) (lim : m ≤ 2*i)
    (lo : 2^(i+j+2) < b+2*2^j) (hi : b+2^j+2^m ≤ 2^(i+j+2))
    (n t : Nat) (pos : 0 < n) :
    2*t ≤ (2*(i+j+2)-m)*width b (orbit b n t)
          + (2*(i+j+2)+m) + 2*(b^3-n) := by
  rw [width_eq hb, orbit_eq hb]
  exact DyadicGrowth.all_positive hb (i := i) (j := j) (m := m) ⟨hm, lim, lo, hi⟩ n t pos

#print axioms Ordinary.width_eq
#print axioms Ordinary.reversal
#print axioms Ordinary.orbit_eq
#print axioms Ordinary.palindrome
#print axioms Ordinary.equivalence
#print axioms Ordinary.ternary
#print axioms Ordinary.six_a
#print axioms Ordinary.six_b
#print axioms Ordinary.increasing
#print axioms Ordinary.growth

end Ordinary
