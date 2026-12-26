import GuardWords

/-!
An unrestricted-base comparison table for finite-time palindrome
avoidance. Left and right data are independent. The first step decides
the comparison, then a uniform bound excludes every further hit.
-/
namespace Guard
open Coded
open Middle (width next upper)
open Ordinary (rev orbit)
variable {b : Nat} (hb : 1 < b) {k u t : Nat} {X Y : Word b}

def Comparison (k u t : Nat) (X Y : Word b) :=
  let n := input hb k u X Y
  width hb n = 2*(k+1+X.length)+u ∧ n ≠ rev b n ∧
    (orbit b n 1 = rev b (orbit b n 1) ↔ Below X Y) ∧
    (∀ i, 2 ≤ i → i ≤ t+1 → orbit b n i ≠ rev b (orbit b n i)) ∧
    (Avoid b n (t+1) ↔ ¬Below X Y)

theorem compare_of (hk : 0 < k) (eq : X.length = Y.length)
    (safe : ∀ n i, Ends hb n k → 0 < i → i ≤ t → orbit b n i ≠ rev b (orbit b n i)) :
    Comparison hb k u t X Y := by
  have s := head hb hk u eq
  have p := compare hb hk u eq
  have e := Head.result hb s
  refine ⟨size hb hk u eq,?_,e.2.trans p,?_,(head_iff hb s
      (fun i a c => safe _ i e.1 a c)).trans (not_congr p)⟩
  · intro pal
    have := (pal_iff hb _).mp pal 0 (by rw [size hb hk u eq]; omega)
    have := fixed hb hk u eq hk
    omega
  · intro i a c
    rw [show i = 1+(i-1) by omega,Middle.shift]
    exact safe _ (i-1) e.1 (by omega) (by omega)

theorem comparison (radix : 4 ≤ b) (hk : 0 < k) (eq : X.length = Y.length) (h : t ≤ k) :
    Comparison hb k u t X Y :=
  compare_of hb hk eq (fun _ _ ends p q => any_base hb radix ends p (by omega))

theorem comparison_fast (radix : 5 ≤ b) (hk : 0 < k) (eq : X.length = Y.length)
    (h : 4*t+6 ≤ 6*k) : Comparison hb k u t X Y :=
  compare_of hb hk eq (fun _ _ ends p q => fast hb radix ends p (by omega))

theorem comparison_decimal {A B : Word 10} (hk : 0 < k) (eq : A.length = B.length)
    (h : 5*t+9 ≤ 8*k) : Comparison (by decide) k u t A B :=
  compare_of (by decide) hk eq (fun _ _ ends p q => decimal ends p (by omega))

/-- Replace the uniform sufficient budget by one exact reference width.
The reference can be evaluated up to the requested horizon alone. -/
theorem comparison_at {r : Nat} (radix : 4 ≤ b) (hk : 0 < k) (eq : X.length = Y.length)
    (rr : 0 < r) (cap : 2^(r-1) < b)
    (budget : t+r*gain hb k t ≤ r*k+gain hb k t) : Comparison hb k u t X Y := by
  have all : ∀ i, i ≤ t → i+r*gain hb k i ≤ r*k+gain hb k i := by
    clear hk eq
    induction t with
    | zero =>
      intro i h
      rwa [show i = 0 by omega]
    | succ t ih =>
      have bits : upper hb (ref b k t) 0 ≤ 1 := Middle.bit_bound hb _ _
      have g := advance hb k t
      have f : r*gain hb k (t+1) = r*gain hb k t + r*upper hb (ref b k t) 0 := by
        rw [g,Nat.mul_add]
      intro i h
      by_cases last : i = t+1
      · rwa [last]
      exact ih (by omega) i (by omega)
  exact compare_of hb hk eq (fun _ i ends p q => protected_time hb radix rr cap ends p (all i q))

#print axioms Guard.comparison
#print axioms Guard.comparison_fast
#print axioms Guard.comparison_decimal
#print axioms Guard.comparison_at
end Guard
