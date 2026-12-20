import DecimalEnvelope
import CheckSix

/-! The exact universal tradeoff through weight six. -/
namespace FourPhase.Prefix.Numeric
open Orbit Ordinary

theorem consecutive {a b d m : Nat} {f : Nat → Tree} (ok : Valid a b d m f)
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

set_option maxRecDepth 30000
set_option maxHeartbeats 36000000
theorem nineteen :
    orbit 10 196 19 = 16403234045 ∧ hits 196 19 = 0 ∧
    price CardsSix.deck 7 (orbit 10 196 19) = 16 := by
  simp [hits,hit,orbit,rev,revAcc]
  decide +kernel

theorem sixth {n : Nat} (pos : 0 < n) (t : Nat) :
    6 * hits n t ≤ t + 48 := by
  have := frequency CardsSix.checked pos t
  omega

theorem window {n : Nat} (pos : 0 < n) {s t : Nat} (le : s ≤ t) :
    8*hits n t + 5*s ≤ 8*hits n s + 5*t + 12 ∧
    3*hits n t + s ≤ 3*hits n s + t + 15 ∧
    6*hits n t + s ≤ 6*hits n s + t + 48 := by
  have u := (Ordinary.increasing (b:=10) (by decide) pos s).1
  have v := consecutive CardsSix.checked pos le
  have x := (charge CardsSix.checked u).1
  have y := consecutive CardsThree.checked pos le
  have z := (charge CardsThree.checked u).1
  have e := consecutive CardsEight.checked pos le
  have f := (charge CardsEight.checked u).1
  omega

/-- Over all decimal orbits and all times, only three finite examples
    are needed to test a nonnegative linear bound with b <= 6*a. -/
theorem classification {a b c : Nat} (lim : b ≤ 6*a) :
    (∀ n t, 0 < n → b*hits n t ≤ a*t+c) ↔
    4*b ≤ 4*a+c ∧ 9*b ≤ 12*a+c ∧ 11*b ≤ 18*a+c := by
  constructor
  · intro bound
    have u := bound 10000 4 (by decide)
    have v := bound 10000 12 (by decide)
    have w := bound 10000 18 (by decide)
    rw [leading_hits.1,Nat.mul_comm b 4,Nat.mul_comm a 4] at u
    rw [leading_hits.2.1,Nat.mul_comm b 9,Nat.mul_comm a 12] at v
    rw [leading_hits.2.2,Nat.mul_comm b 11,Nat.mul_comm a 18] at w
    exact ⟨u,v,w⟩
  · rintro ⟨u,v,w⟩ n t hn
    exact envelope (simple n t) (quick hn t).1 (quick hn t).2 (sixth hn t) lim u v w

theorem attained {n : Nat} (pos : 0 < n) (t : Nat) :
    2*hits n t ≤ t+6 ∧ 3*hits n t ≤ t+15 ∧ 4*hits n t ≤ t+26 ∧
    5*hits n t ≤ t+37 ∧ 6*hits n t ≤ t+48 ∧
    2*hits 10000 12 = 12+6 ∧ 3*hits 10000 12 = 12+15 ∧ 4*hits 10000 18 = 18+26 ∧
    5*hits 10000 18 = 18+37 ∧ 6*hits 10000 18 = 18+48 := by
  have := leading_hits
  have := quick pos t
  have := sixth pos t
  omega

theorem strict_196 (t : Nat) (pos : 0 < t) : 6*hits 196 t < t ∧
    (19 ≤ t → 6*hits 196 t + 3 ≤ t) := by
  have h := nineteen
  by_cases a : 19 ≤ t
  · have v := consecutive CardsSix.checked (n:=196) (by decide) a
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
    have := m 19 (by omega)
    omega

#print axioms FourPhase.Prefix.Numeric.consecutive
#print axioms FourPhase.Prefix.Numeric.nineteen
#print axioms FourPhase.Prefix.Numeric.sixth
#print axioms FourPhase.Prefix.Numeric.window
#print axioms FourPhase.Prefix.Numeric.classification
#print axioms FourPhase.Prefix.Numeric.attained
#print axioms FourPhase.Prefix.Numeric.strict_196
end FourPhase.Prefix.Numeric
