import MidRecords

/-! Exact lengths of uninterrupted initial runs of decimal palindromes. -/
namespace FourPhase.Middle
open Orbit Prefix Early
variable {n : Nat}

theorem pair (p : 0 < n) (a : hit n = 1) (b : hit (next n) = 1) :
    δ n = 0 ∧ x (next n) = scale 2 (x n) := by
  have u : δ n = 0 := by
    have s := low_eq n 0
    rw [double a,scale,symmetric b,show carry (dec n) 0 = 0 by rfl] at s
    have : δ n ≤ 1 := by have := size_step n; unfold δ; omega
    by_cases v : δ n = 1
    · have := (end_carry p).2 v
      omega
    · omega
  exact ⟨u,(Early.flat p b u).trans (double a)⟩

theorem ceiling (n t : Nat) : visits n t ≤ t+1 := by
  induction t generalizing n with
  | zero =>
    rw [Early.visits,hits]
    unfold hit; split <;> decide
  | succ t ih =>
    rw [Early.visits,← passed (n:=n) t]
    have := ih (next n)
    have : hit n ≤ 1 := by unfold hit; split <;> decide
    omega

theorem uninterrupted (p : 0 < n) (t : Nat) :
    visits n t = t+1 ↔ hit n = 1 ∧ ∀ j, 2^t * x n j < 10 := by
  induction t generalizing n with
  | zero =>
    simp only [Early.visits,hits,Nat.add_zero,Nat.pow_zero,Nat.one_mul]
    exact ⟨fun h => ⟨h,fun _ => small ..⟩,And.left⟩
  | succ t ih =>
    rw [Early.visits,← passed (n:=n) t]
    have c := ceiling (next n) t
    have : hit n ≤ 1 := by unfold hit; split <;> decide
    have e := ih (n:=next n) (by unfold next; omega)
    constructor
    · intro h
      have a : hit n = 1 := by omega
      have b := e.mp (by omega)
      refine ⟨a,fun j => ?_⟩
      have l := b.2 j
      rw [(pair p a b.1).2,scale] at l
      rw [Nat.pow_succ,Nat.mul_assoc]
      exact l
    · rintro ⟨a,z⟩
      have u (j : Nat) : q n j < 10 := by
        rw [double a,scale]
        have m : 1 ≤ 2^t := Nat.pow_pos (by decide)
        have s := Nat.mul_le_mul_right (2*x n j) m
        have g := z j
        rw [Nat.pow_succ,Nat.mul_assoc] at g
        omega
      obtain ⟨b,r,_⟩ := no_carry p u
      have f := e.mpr ⟨b,fun j => by
        rw [r,double a,scale,← Nat.mul_assoc,← Nat.pow_succ]
        exact z j⟩
      omega

theorem consecutive (p : 0 < n) (t : Nat) :
    hits n (t+1) = t+1 ↔ hit (next n) = 1 ∧ ∀ j, 2^t * x (next n) j < 10 := by
  rw [← passed (n:=n) t]; exact uninterrupted (by unfold next; omega) t

#print axioms FourPhase.Middle.pair
#print axioms FourPhase.Middle.uninterrupted
#print axioms FourPhase.Middle.consecutive
end FourPhase.Middle
