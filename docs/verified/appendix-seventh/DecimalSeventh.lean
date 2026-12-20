import DecimalCentury
import CheckSeven

/-! Optimal constants for decimal palindrome visits. The slope 1/7
is a uniform upper bound. Its asymptotic optimality is not asserted. -/
namespace FourPhase.Prefix.Numeric
open Orbit Ordinary

theorem classification7 {a b c : Nat} (lim : b ≤ 7*a) :
    ((∀ n t, 0 < n → b*hits n t ≤ a*t+c) ↔
      4*b ≤ 4*a+c ∧ 9*b ≤ 12*a+c ∧ 11*b ≤ 18*a+c) ∧
    ((∀ n t, 0 < n → b*(hit n + hits n t) ≤ a*t+c) ↔
      b ≤ c ∧ 4*b ≤ 3*a+c ∧ 9*b ≤ 11*a+c ∧ 11*b ≤ 17*a+c) :=
  both CardsSeven.checked lim

theorem seventh {n : Nat} (pos : 0 < n) (t : Nat) :
    7*hits n t ≤ t+59 ∧ 7*(hit n + hits n t) ≤ t+60 ∧
    7*hits 10000 18 = 18+59 ∧ 7*(hit 10001 + hits 10001 17) = 17+60 := by
  have h := frequency CardsSeven.checked pos t
  have v := inclusive CardsSeven.checked pos t
  rw [Nat.one_mul] at h v
  have := leading_hits
  have := inclusive_hits
  omega

theorem window7 {n s t : Nat} (pos : 0 < n) (le : s ≤ t) :
    7*hits n t + s ≤ 7*hits n s + t + 59 := by
  have v := between CardsSeven.checked pos le
  have u := (charge CardsSeven.checked (increasing (b:=10) (by decide) pos s).1).1
  rw [Nat.one_mul,Nat.one_mul] at v
  omega

theorem hundred : price CardsSeven.deck 8 (orbit 10 196 100) = 18 := by
  rw [century.1]
  decide +kernel

theorem decimal196 (t : Nat) (pos : 0 < t) :
    7*hits 196 t < t ∧ (100 ≤ t → 7*hits 196 t + 82 ≤ t) :=
  start196 CardsSeven.checked hundred t pos

#print axioms FourPhase.Prefix.Numeric.classification7
#print axioms FourPhase.Prefix.Numeric.seventh
#print axioms FourPhase.Prefix.Numeric.window7
#print axioms FourPhase.Prefix.Numeric.hundred
#print axioms FourPhase.Prefix.Numeric.decimal196
end FourPhase.Prefix.Numeric
