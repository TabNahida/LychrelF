import PeakZero

/-! The first twelve record times, including the two conventions
and bounds on arbitrarily placed segments of trajectories. -/
namespace FourPhase.Prefix.Peaks
open Orbit Ordinary

theorem schedule : (List.range 12).map (fun j => time (j+1)) =
    [1,2,3,4,6,8,10,11,12,16,18,53] := by decide +kernel

theorem exact_times {d : Nat} {f : Nat → Tree} (ok : Valid d f) (t j : Nat) (hj : j ≤ 12) :
    ((∃ n, 0 < n ∧ j ≤ hits n t) ↔ time j ≤ t) ∧
    ((∃ n, 0 < n ∧ j ≤ hit n + hits n t) ↔ time j ≤ t+1) := by
  exact ⟨minimum ok t j hj,strict_minimum ok t j hj⟩

theorem add_orbit (n s t : Nat) : orbit 10 n (s+t) = orbit 10 (orbit 10 n s) t := by
  induction t with
  | zero => rfl
  | succ t ih => rw [Nat.add_succ,orbit,ih,orbit.eq_2]

theorem add_hits (n s t : Nat) : hits n (s+t) = hits n s + hits (orbit 10 n s) t := by
  induction t with
  | zero => simp [hits]
  | succ t ih => rw [Nat.add_succ,hits,ih,Nat.add_assoc s t 1,add_orbit n s (t+1),hits.eq_2 (orbit 10 n s),Nat.add_assoc]

theorem segment {d : Nat} {f : Nat → Tree} (ok : Valid d f) {n : Nat}
    (pos : 0 < n) (s t j : Nat) (hj : j ≤ 12)
    (att : hits n s + j ≤ hits n (s+t)) : time j ≤ t := by
  have x := (increasing (b:=10) (by decide) pos s).1
  rw [add_hits] at att
  exact (minimum ok _ j hj).mp ⟨_, x, by omega⟩

theorem twelve {d : Nat} {f : Nat → Tree} (ok : Valid d f) {n : Nat}
    (pos : 0 < n) (s : Nat) :
    hits n (s+52) ≤ hits n s + 11 ∧ hits n 53 ≤ 12 ∧
    hit n + hits n 51 ≤ 11 ∧ hit n + hits n 52 ≤ 12 ∧
    hits 10000 52 = 11 ∧ hits 10000 53 = 12 ∧
    hit 10001 + hits 10001 51 = 11 ∧ hit 10001 + hits 10001 52 = 12 := by
  have a (m s : Nat) (hm : 0 < m) : hits m (s+52) ≤ hits m s + 11 := by
    apply Nat.le_of_not_lt
    intro e
    have x := segment ok hm s 52 12 (by decide) (by omega)
    exact (by decide : ¬ time 12 ≤ 52) x
  have b : hit n + hits n 51 ≤ 11 := by
    apply Nat.le_of_not_lt
    intro e
    have x := strict_lower ok pos 51 12 (by decide) (by omega)
    exact (by decide : ¬ time 12 ≤ 51+1) x
  have step (m t : Nat) : hits m (t+1) ≤ hits m t + 1 := by
    rw [hits]; unfold hit; split <;> omega
  have c : hits n 52 ≤ 11 := by
    have h := a n 0 pos
    rw [hits.eq_1,Nat.zero_add] at h
    exact h
  have z : hits 10000 52 = 11 := by
    have h := a 10000 0 (by decide)
    rw [hits.eq_1,Nat.zero_add] at h
    have r := record11
    have e := mono 10000 (by decide : 18 ≤ 52)
    omega
  have d : next 10000 = 10001 := by simp [next,rev,revAcc]
  have e := shift_hits 10000 51
  have g := shift_hits 10000 52
  rw [d] at e g
  have k := step n 51
  have l := step n 52
  rw [show 51+1=52 by decide] at e k
  rw [show 52+1=53 by decide] at g l
  have q := record12
  refine ⟨a _ s pos,?_,b,?_,z,q,?_,?_⟩ <;> omega

#print axioms FourPhase.Prefix.Peaks.schedule
#print axioms FourPhase.Prefix.Peaks.exact_times
#print axioms FourPhase.Prefix.Peaks.segment
#print axioms FourPhase.Prefix.Peaks.twelve
end FourPhase.Prefix.Peaks
