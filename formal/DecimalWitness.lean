import DecimalDelay

/-!
A finite computation only supplies witnesses. Minimality comes from
Safe, which puts no bound on the length of the input.
-/
namespace DecimalDelay
open Coded Middle Ordinary
open Guard.Budget (ten)
set_option maxHeartbeats 1300000

def flip : Nat → Nat → Nat → Nat
  | 0, _, a => a
  | k+1, x, a => if x == 0 then a else flip k (x / 10) (10*a+x%10)

theorem flip_correct {k x : Nat} (h : x < 10^k) (a : Nat) :
    flip k x a = revAcc 10 x a := by
  induction k generalizing x a with
  | zero =>
    have hz : x=0 := by simp at h; omega
    simp [hz, flip, revAcc]
  | succ k ih =>
    by_cases hx : x = 0
    · simp [hx, flip, revAcc]
    · rw [flip, ite_eq_right (by simpa using hx), revAcc, dite_eq_left ⟨by decide, by omega⟩]
      apply ih
      rw [Nat.pow_succ] at h
      omega

def test : Nat → Nat → Bool
  | 0, x => x < 10^64 && x == flip 64 x 0
  | i+1, x => x < 10^64 && test i (x+flip 64 x 0)

theorem test_ok {x i : Nat} (h : test i x = true) :
    orbit 10 x i = rev 10 (orbit 10 x i) := by
  induction i generalizing x with
  | zero =>
    simp only [test, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
    rw [orbit, rev, ← flip_correct h.1]; exact h.2
  | succ i ih =>
    simp only [test, Bool.and_eq_true, decide_eq_true_eq] at h
    rw [shift]
    apply ih
    rw [next, rev, ← flip_correct h.1]
    exact h.2

def three (x y : Nat) : List Nat :=
  [x%10+y%10, x/10%10+y/10%10, x/100%10+y/100%10]

theorem units (w : Word 10) (x : Nat) (eq : fromLow w = x) :
    atPos w 0 = x%10 ∧ atPos w 1 = x/10%10 ∧ atPos w 2 = x/100%10 := by
  have div (i : Nat) : fromLow (w.drop i) / 10 = fromLow (w.drop (i+1)) := by
    rw [Middle.split, Nat.add_mul_div_left _ _ (by decide : 0 < 10),
        Nat.div_eq_of_lt (small ten w i), Nat.zero_add]
  have mod (i : Nat) : fromLow (w.drop i) % 10 = atPos w i := by
    rw [Middle.split, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (small ten w i)]
  have head : fromLow (w.drop 0) = x := by simpa using eq
  have last : x / 100 = x / 10 / 10 := by rw [Nat.div_div_eq_div_mul]
  rw [last, ←head, div, div]
  exact ⟨(mod 0).symm,(mod 1).symm,(mod 2).symm⟩

theorem seen_three (x : Nat) : seen x 3 = three x (rev 10 x) := by
  have u := units (digits ten x) x (EndpointGrowth.standard_form ten x).1
  have v := units (digits ten x).reverse (rev 10 x) (reversal ten x).symm
  simp only [seen, block, pair, low, high, three, u.1, u.2.1, u.2.2, v.1, v.2.1, v.2.2]

def slow (a b c : Nat) : Bool :=
  a == 17 && (((b == 8 || b == 17) && (c == 2 || c == 11)) ||
             (b == 18 && (c == 0 || c == 1 || c == 10)))

def Exact (a b c t : Nat) : Prop :=
  1 ≤ t ∧ t ≤ 16 ∧ (t = 16 ↔ slow a b c = true) ∧
  Safe [a,b,c] false (t-1) ∧
  ∃ x, 100000 ≤ x ∧ seen x 3 = [a,b,c] ∧ orbit 10 x t = rev 10 (orbit 10 x t)

def entry (row c : Nat) := (row / (16^c)) % 16 + 1

def Cert (a b c row t x : Nat) (q : List Nat) (n : Nat) : Prop :=
  entry row c = t ∧ 1 ≤ t ∧ t ≤ 16 ∧ (t = 16 ↔ slow a b c = true) ∧
  (allows [a,b,c] false q false ∧ t-1 ≤ n) ∧
  100000 ≤ x ∧ x < 10^64 ∧ three x (flip 64 x 0) = [a,b,c] ∧ test t x = true

instance (a b c row t x : Nat) (q : List Nat) (n : Nat) :
    Decidable (Cert a b c row t x q n) := by
  unfold Cert
  infer_instance

theorem certify {a b c row : Nat} (t x : Nat) {q : List Nat} {n : Nat}
    (low : Safe q false n) (ok : Cert a b c row t x q n) : Exact a b c (entry row c) := by
  obtain ⟨e,lo,hi,eq,r,size,bound,start,last⟩ := ok
  rw [e]
  refine ⟨lo,hi,eq,weaken low r,x,size,?_,test_ok last⟩
  rw [seen_three, rev, ← flip_correct bound]
  exact start
#print axioms DecimalDelay.certify
end DecimalDelay
