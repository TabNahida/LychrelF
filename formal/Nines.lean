import MaximumDelay

/-!
For every D ≥ 3 the first post-start palindrome from D decimal nines
requires at least 2D+10 additions. Equality occurs at D = 3.
-/
namespace Nines
open Ordinary Maximum

set_option maxHeartbeats 90000000
set_option maxRecDepth 15000

def testWord (n : Nat) : Nat → Bool
  | 0 => true
  | k+1 => let r := rev 10 n; decide (n ≠ r) && testWord (n+r) k

theorem sound {n k : Nat} (ok : testWord n k = true) (t : Nat) (lt : t < k) :
    orbit 10 n t ≠ rev 10 (orbit 10 n t) := by
  induction k generalizing n t with
  | zero => omega
  | succ k ih =>
    simp only [testWord,Bool.and_eq_true,decide_eq_true_eq] at ok
    cases t with
    | zero => exact ok.1
    | succ t =>
      rw [Nat.add_comm t 1,Middle.shift]
      exact ih ok.2 _ (by omega)

theorem early : (List.range 41).all (fun i =>
    testWord (2*(10^(i+3)-1)) (2*(i+3)+9)) = true := by
  decide +kernel

theorem later : coefficient (b:=10) (by decide) 98 =
    88978220815932788127045936811376048097722011 := by
  decide +kernel

theorem size98 : Middle.width (b:=10) (by decide) (coefficient (b:=10) (by decide) 98) = 44 := by
  rw [later]
  decide +kernel

theorem delay {D t : Nat} (hd : 3 ≤ D) (ht : 0 < t)
    (pal : orbit 10 (10^D-1) t = rev 10 (orbit 10 (10^D-1) t)) : 2*D+10 ≤ t := by
  by_cases d : 44 ≤ D
  · have := boost (b:=10) (by decide) (D:=D) (by decide) (by omega) ht pal d size98
    omega
  have p := List.all_eq_true.mp early (D-3) (List.mem_range.mpr (by omega))
  rw [Nat.sub_add_cancel hd] at p
  have init : orbit 10 (10^D-1) 1 = 2*(10^D-1) := by
    have h := Maximum.follows (b:=10) (by decide) (D:=D) (t:=1) (by omega)
      (by rw [(first_two (b:=10) (by decide)).1]
          have v : Middle.width (b:=10) (by decide) 1 = 1 := by decide +kernel
          rw [v]; omega)
    rw [(first_two (b:=10) (by decide)).1] at h
    exact h
  apply Classical.byContradiction
  intro short
  rw [show t = 1+(t-1) by omega,Middle.shift,init] at pal
  exact sound p _ (by omega) pal

theorem sharp : orbit 10 (10^3-1) 16 = 8939779398 ∧
    orbit 10 (10^3-1) 16 = rev 10 (orbit 10 (10^3-1) 16) := by
  decide +kernel

theorem first : ∀ t, 0 < t → t < 16 →
    orbit 10 999 t ≠ rev 10 (orbit 10 999 t) := by
  intro t pos small hit
  have := delay (D:=3) (by decide) pos hit
  omega

#print axioms Nines.early
#print axioms Nines.later
#print axioms Nines.delay
#print axioms Nines.sharp
end Nines
