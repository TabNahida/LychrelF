import DecimalBoth

/-! A prefix estimate with an explicit starting credit. -/
namespace FourPhase.Prefix.Numeric
open Orbit Ordinary

theorem between {a b d m : Nat} {f : Nat → Tree} (ok : Valid a b d m f)
    {n : Nat} (pos : 0 < n) {s t : Nat} (le : s ≤ t) :
    b*hits n t + a*s + price f d (orbit 10 n t) ≤
    b*hits n s + a*t + price f d (orbit 10 n s) := by
  induction t with
  | zero => rw [show s=0 by omega]; exact Nat.le_refl _
  | succ t ih =>
    by_cases e : s = t+1
    · rw [e]; exact Nat.le_refl _
    have u := ih (by omega)
    have v := (charge ok (Ordinary.increasing (b:=10) (by decide) pos t).1).2
    rw [hits,Nat.mul_add,Nat.mul_succ,show orbit 10 n (t+1) = next (orbit 10 n t) by rfl]
    omega

set_option maxRecDepth 60000
set_option maxHeartbeats 120000000

theorem century : orbit 10 196 100 = 44757771534490515617290699271561508443627774644 ∧
    hits 196 100 = 0 := by
  simp [hits,hit,orbit,rev,revAcc]

theorem start196 {f : Nat → Tree} {d : Nat} (ok : Valid 1 7 d 59 f)
    (fund : price f d (orbit 10 196 100) = 18) (t : Nat) (pos : 0 < t) :
    7*hits 196 t < t ∧ (100 ≤ t → 7*hits 196 t + 82 ≤ t) := by
  have h := century
  by_cases a : 100 ≤ t
  · have v := between ok (n:=196) (by decide) a
    rw [Nat.one_mul,Nat.one_mul] at v
    omega
  · have m (k : Nat) (h : t ≤ k) : hits 196 t ≤ hits 196 k := by
      induction k with
      | zero => omega
      | succ k ih =>
        by_cases e : t = k+1
        · rw [e]; exact Nat.le_refl _
        have := ih (by omega)
        rw [hits.eq_2 _ k]
        omega
    have := m 100 (by omega)
    omega

#print axioms FourPhase.Prefix.Numeric.between
#print axioms FourPhase.Prefix.Numeric.century
#print axioms FourPhase.Prefix.Numeric.start196
end FourPhase.Prefix.Numeric
