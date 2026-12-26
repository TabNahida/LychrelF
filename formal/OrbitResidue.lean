import Ordinary

/-! Congruence restrictions on how far an integer can be from an ancestor.
They apply with leading zeros lost by ordinary reversal, in any base. -/
namespace OrbitResidue
open Ordinary

variable {b : Nat} (hb : 1 < b)
include hb

theorem accumulator (n r : Nat) :
    revAcc b n r % (b-1) = (r+n) % (b-1) := by
  induction n using Nat.strongRecOn generalizing r with
  | ind n ih =>
    by_cases hn : n = 0
    · simp [hn,revAcc]
    rw [revAcc,dite_eq_left ⟨hb,by omega⟩,ih _ (Nat.div_lt_self (by omega) hb)]
    have h (x : Nat) : b*x = (b-1)*x + x := by
      rw [← Nat.succ_mul, show (b-1).succ = b by omega]
    have a : b*r + n%b + n/b = (b-1)*r + (r + n%b + n/b) := by
      rw [h r]
      omega
    have t := Nat.mod_add_div n b
    rw [h (n/b)] at t
    have c : r+n = (b-1)*(n/b) + (r + n%b + n/b) := by omega
    rw [a,c,Nat.mul_add_mod,Nat.mul_add_mod]

theorem reversal (n : Nat) : rev b n % (b-1) = n % (b-1) := by
  simpa [rev] using accumulator hb n 0

theorem residue (n t : Nat) :
    orbit b n t % (b-1) = 2^t*n % (b-1) := by
  induction t with
  | zero => simp [orbit]
  | succ t ih =>
    change (orbit b n t + rev b (orbit b n t)) % (b-1) = _
    rw [Nat.pow_succ',Nat.mul_assoc,Nat.two_mul,Nat.add_mod,reversal hb,ih,← Nat.add_mod]

theorem necessary (n : Nat) {k t : Nat} (base : 2^k ∣ b-1) (steps : k ≤ t) :
    2^k ∣ orbit b n t := by
  apply Nat.dvd_of_mod_eq_zero
  rw [← Nat.mod_mod_of_dvd _ base,residue hb,Nat.mod_mod_of_dvd _ base]
  exact Nat.mod_eq_zero_of_dvd
    (Nat.dvd_trans (Nat.pow_dvd_pow 2 steps) (Nat.dvd_mul_right _ _))

theorem limit {n y k t : Nat} (base : 2^k ∣ b-1) (miss : ¬ 2^k ∣ y)
    (hit : orbit b n t = y) : t < k := by
  apply Nat.lt_of_not_ge
  intro past
  exact miss (hit ▸ necessary hb n base past)

#print axioms residue
#print axioms limit
end OrbitResidue
