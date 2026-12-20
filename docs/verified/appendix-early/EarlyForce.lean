import EarlyCheck
import EarlyTrace

/-! Direct consequences of the two finite clocks for ordinary orbits. -/
namespace FourPhase.Early
open Orbit Ordinary

def visits (n t : Nat) := hit n + hits n t
def Day (s t j : Nat) :=
   (s=0 ∧ t=11 ∧ j=9) ∨ (s=0 ∧ t=15 ∧ j=10) ∨
   (s=0 ∧ t=17 ∧ j=11) ∨ (s=18 ∧ t=7 ∧ j=6)

theorem frame {s t j : Nat} (h : Day s t j) :
    (s=0 ∨ s=18) ∧ s+(t+1) ≤ 26 ∧ expected s (t+1) = j ∧
      expected (s+1) t + 1 = j ∧ marks (s+t) = 1 := by
  rcases h with ⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩ <;> decide

theorem end_day {n s t j : Nat} (p : 0 < n) (d : Day s t j) : 512 ≤ credit n (s+(t+1)) := by
  have z := limits checked p
  rcases d with ⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩
  · exact z.2.1
  · exact z.2.2.1
  · exact Nat.le_of_eq z.2.2.2.1.symm
  · exact Nat.le_of_eq z.2.2.2.2.symm

theorem positive {n s t j : Nat} (p : 0 < n) (d : Day s t j) (reach : j ≤ hits n (t+1)) :
    hits n (t+1) = j ∧ Follows n s (t+1) := by
  have f := frame d
  have z := limits checked p
  have a : credit n s ≤ 512 := by
    rcases f.1 with rfl|rfl
    · exact Nat.le_of_eq z.1
    · exact Nat.le_of_eq z.2.2.2.1
  have e := tight checked p f.2.1 a (end_day (pos_step p (t+1)) d) (by rw [f.2.2.1]; exact reach)
  rw [f.2.2.1] at e
  exact e

theorem inclusive {n s t j : Nat} (p : 0 < n) (d : Day s t j) (reach : j ≤ visits n t) :
    hit n = 1 ∧ visits n t = j ∧ Follows n (s+1) t := by
  have f := frame d
  unfold visits at *
  have h : hit n = 1 := by
    apply Classical.byContradiction
    intro bad
    have hn : hit n = 0 := by
      have : hit n ≤ 1 := by unfold hit; split <;> decide
      omega
    have u : j ≤ hits n (t+1) := by rw [hits]; omega
    have z := positive p d u
    have z' := (z.2 t (by omega)).1
    rw [f.2.2.2.2] at z'
    have k := z.1
    rw [hits] at k
    change hit (orbit 10 n (t+1)) = 1 at z'
    omega
  have w := end_day (pos_step p t) d
  rw [show s+(t+1)=s+1+t by omega] at w
  have y := f.2.2.2.1
  have z := tight checked p (s:=s+1) (t:=t) (by have := f.2.1; omega)
    (opening checked p h f.1) w (by omega)
  exact ⟨h,by have := z.1; omega,z.2⟩

theorem passed {n : Nat} (t : Nat) : visits (next n) t = hits n (t+1) := by
  have u (k : Nat) : orbit 10 n (k+1) = orbit 10 (next n) k := by
    induction k with
    | zero => rfl
    | succ k ih => rw [orbit,ih,orbit.eq_2]
  induction t with
  | zero => exact Nat.add_comm _ _
  | succ t ih =>
    unfold visits at ih ⊢
    rw [hits.eq_2 (next n),← Nat.add_assoc,ih,hits.eq_2 n (t+1),u (t+1)]

theorem six {n : Nat} (p : 0 < n) (h : 6 ≤ hits n 8) :
    hits n 8 = 6 ∧ Follows n 18 8 := positive p (show Day 18 7 6 by unfold Day; decide) h

#print axioms FourPhase.Early.positive
#print axioms FourPhase.Early.inclusive
#print axioms FourPhase.Early.passed
#print axioms FourPhase.Early.six
end FourPhase.Early
