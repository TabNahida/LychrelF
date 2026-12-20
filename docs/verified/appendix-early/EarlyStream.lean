import EarlyForce

/-!
Pointwise arithmetic on an infinite list of digits padded with zeros.
For a candidate carry sequence it suffices to verify both directions
of the column rule. The last implication makes an overflow linear in
the previous and current entries, including the newly inserted one.
-/
namespace FourPhase.Early
open Orbit Ordinary Prefix
abbrev Seq := Nat → Nat
def delay (f : Seq) : Seq
  | 0 => 0
  | j+1 => f j
def adj (f : Seq) : Seq := fun j => f j + delay f j
def scale (k : Nat) (f : Seq) : Seq := fun j => k*f j
def Bits (f : Seq) := ∀ j, f j ≤ 1

theorem digits_eq {n : Nat} (h : ∀ j, x n j = y n j) : hit n = 1 := by
  have e : dec n = (dec n).reverse := by
    apply List.ext_getElem
    · simp
    intro i a b
    have k := h i
    unfold x y atPos at k
    rw [List.getElem?_eq_getElem a,List.getElem?_eq_getElem b] at k
    exact Fin.ext k
  exact ite_eq_left ((palindrome (by decide) n).mpr e)

theorem low_eq (n j : Nat) :
    q n j + carry (dec n) j = 10*carry (dec n) (j+1) + x (next n) j := column n j

/-- A palindromic output without growth forces a carry-free addition. -/
theorem flat {n : Nat} (p : 0 < n) (pal : hit (next n) = 1) (no : δ n = 0) :
    x (next n) = q n := by
  have u : ∀ j, carry (dec n) j = 0 ∧ h n j = 0 := by
    intro j
    induction j with
    | zero => exact ⟨rfl,(end_carry p).1.trans no⟩
    | succ j ih =>
      have a := low_eq n j
      have b := high_all n j
      rw [no,Nat.add_zero j,← symmetric pal] at b
      have bit : h n (j+1) ≤ 1 := bit_bound ..
      omega
  funext j
  have := low_eq n j
  have := (u j).1
  have := (u (j+1)).1
  omega

theorem no_carry {n : Nat} (p : 0 < n) (l : ∀ j, q n j < 10) :
    hit (next n) = 1 ∧ x (next n) = q n ∧ δ n = 0 := by
  have u (j : Nat) : carry (dec n) j = 0 := by
    induction j with
    | zero => rfl
    | succ j ih =>
      have := low_eq n j
      have := l j
      omega
  have f (j : Nat) : h n j = 0 := u _
  have z : δ n = 0 := (end_carry p).1.symm.trans (f 0)
  have r : x (next n) = q n := by
    funext j
    have := low_eq n j
    have := u j
    have := u (j+1)
    omega
  refine ⟨digits_eq ?_,r,z⟩
  intro j
  have := high_all n j
  rw [f,f,z,Nat.add_zero j] at this
  rw [r]; omega

theorem double {n : Nat} (pal : hit n = 1) : q n = scale 2 (x n) := by
  funext j
  simp [q,scale,←symmetric pal,Nat.two_mul]

structure Valid (n : Nat) (d : Seq) : Prop where
  bits : Bits d
  low (j : Nat) : (q n j + delay d j)/10 = d j
  high (j : Nat) : (q n j + d (j+1))/10 = d j

namespace Valid
variable {n : Nat} {d : Seq}

theorem c (a : Valid n d) (j : Nat) : carry (dec n) j = delay d j := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [carry,ih,delay]
    exact a.low j

theorem top (a : Valid n d) (j : Nat) : h n j = d j := by
  have b := high_all n j
  have k : y (next n) (j+δ n) < 10 := small ..
  have u := a.high j
  by_cases e : j < size n
  · have z := top a (j+1)
    rw [z] at b
    omega
  · have z : h n j = 0 := by rw [h,show size n-j=0 by omega]; rfl
    have z' : h n (j+1) = 0 := by rw [h,show size n-(j+1)=0 by omega]; rfl
    have m := a.bits (j+1)
    have m₀ := a.bits j
    have g : q n j = 0 := by
      unfold q x y
      have l : (dec n).length ≤ j := Nat.le_of_not_lt e
      rw [padded _ _ l,padded _ _ (by rw [List.length_reverse]; exact l)]
    omega
termination_by size n - j
decreasing_by omega

theorem growth (a : Valid n d) (p : 0 < n) : δ n = d 0 :=
  (end_carry p).1.symm.trans (a.top 0)

theorem sides (a : Valid n d) (j : Nat) :
    q n j + delay d j = 10*d j + x (next n) j ∧
    q n j + d (j+1) = 10*d j + y (next n) (j+δ n) := by
  have f := low_eq n j
  have g := high_all n j
  rw [a.c,a.c,delay] at f
  rw [a.top,a.top] at g
  exact ⟨f,g⟩

theorem shift (a : Valid n d) (p : 0 < n) (u : d 0 = 1)
    {w : Seq} (eq : ∀ j, q n j = 9*d j + w j) :
    q (next n) = adj w := by
  have g := (a.growth p).trans u
  funext j
  unfold q adj
  cases j with
  | zero =>
    have f := (a.sides 0).1
    rw [delay] at f ⊢
    have := (end_carry p).2 g
    have := eq 0
    omega
  | succ j =>
    have f := (a.sides (j+1)).1
    have r := (a.sides j).2
    rw [g] at r
    rw [delay] at f ⊢
    have := eq j
    have := eq (j+1)
    omega
end Valid

/-- No incoming carry can change the outgoing one at these positions. -/
theorem fixed {n : Nat} {d : Seq} (b : Bits d)
    (l : ∀ j, 10*d j ≤ q n j ∧ q n j ≤ 10*d j+8) : Valid n d := by
  have r (j : Nat) : delay d j ≤ 1 := by cases j; exact Nat.zero_le _; exact b _
  exact ⟨b,fun j => by have := r j; have := l j; omega,
         fun j => by have := b (j+1); have := l j; omega⟩

#print axioms FourPhase.Early.digits_eq
#print axioms FourPhase.Early.flat
#print axioms FourPhase.Early.no_carry
#print axioms FourPhase.Early.Valid.sides
#print axioms FourPhase.Early.Valid.shift
end FourPhase.Early
