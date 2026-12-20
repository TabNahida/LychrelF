import PeakClock

/-! Closed computations certify each record, including the special
sixth record. The remaining eleven are attained on the same orbit. -/
namespace FourPhase.Prefix.Peaks
open Ordinary Orbit

set_option maxRecDepth 40000
set_option maxHeartbeats 56000000

def time : Nat → Nat
  | 0 => 0
  | 1 => 1
  | 2 => 2
  | 3 => 3
  | 4 => 4
  | 5 => 6
  | 6 => 8
  | 7 => 10
  | 8 => 11
  | 9 => 12
  | 10 => 16
  | 11 => 18
  | 12 => 53
  | _ => 0

def seed (j : Nat) : Nat := if j=6 then 1000150 else 10000

theorem record0 : hits 10000 0 = 0 := by
  rfl

theorem record1 : hits 10000 1 = 1 := by
  simp [hits,hit,orbit,rev,revAcc]

theorem record2 : hits 10000 2 = 2 := by
  simp [hits,hit,orbit,rev,revAcc]

theorem record3 : hits 10000 3 = 3 := by
  simp [hits,hit,orbit,rev,revAcc]

theorem record4 : hits 10000 4 = 4 := by
  simp [hits,hit,orbit,rev,revAcc]

theorem record5 : hits 10000 6 = 5 := by
  simp [hits,hit,orbit,rev,revAcc]

theorem record6 : hits 1000150 8 = 6 := by
  simp [hits,hit,orbit,rev,revAcc]

theorem record7 : hits 10000 10 = 7 := by
  simp [hits,hit,orbit,rev,revAcc]

theorem record8 : hits 10000 11 = 8 := by
  simp [hits,hit,orbit,rev,revAcc]

theorem record9 : hits 10000 12 = 9 := by
  simp [hits,hit,orbit,rev,revAcc]

theorem record10 : hits 10000 16 = 10 := by
  simp [hits,hit,orbit,rev,revAcc]

theorem record11 : hits 10000 18 = 11 := by
  simp [hits,hit,orbit,rev,revAcc]

theorem record12 : hits 10000 53 = 12 := by
  simp [hits,hit,orbit,rev,revAcc]

theorem records (j : Nat) (bound : j ≤ 12) :
    0 < seed j ∧ hits (seed j) (time j) = j ∧ time j + cost initial j = 53 := by
  have e : j=0 ∨ j=1 ∨ j=2 ∨ j=3 ∨ j=4 ∨ j=5 ∨ j=6 ∨ j=7 ∨ j=8 ∨ j=9 ∨ j=10 ∨ j=11 ∨ j=12 := by omega
  rcases e with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨by decide, record0,by decide +kernel⟩
  · exact ⟨by decide, record1,by decide +kernel⟩
  · exact ⟨by decide, record2,by decide +kernel⟩
  · exact ⟨by decide, record3,by decide +kernel⟩
  · exact ⟨by decide, record4,by decide +kernel⟩
  · exact ⟨by decide, record5,by decide +kernel⟩
  · exact ⟨by decide, record6,by decide +kernel⟩
  · exact ⟨by decide, record7,by decide +kernel⟩
  · exact ⟨by decide, record8,by decide +kernel⟩
  · exact ⟨by decide, record9,by decide +kernel⟩
  · exact ⟨by decide, record10,by decide +kernel⟩
  · exact ⟨by decide, record11,by decide +kernel⟩
  · exact ⟨by decide, record12,by decide +kernel⟩

theorem mono (n : Nat) {s t : Nat} (h : s ≤ t) : hits n s ≤ hits n t := by
  induction t with
  | zero => rw [show s=0 by omega]; exact Nat.le_refl _
  | succ t ih =>
    by_cases e : s = t+1
    · rw [e]; exact Nat.le_refl _
    have := ih (by omega)
    rw [hits.eq_2 n t]
    omega

theorem minimum {f : Nat → Tree} {d : Nat} (ok : Valid d f) (t j : Nat) (hj : j ≤ 12) :
    (∃ n, 0 < n ∧ j ≤ hits n t) ↔ time j ≤ t := by
  obtain ⟨hn,u,v⟩ := records j hj
  constructor
  · rintro ⟨n,h,nj⟩
    have := lower ok h t j hj nj
    omega
  · intro he
    exact ⟨_,hn,Nat.le_trans (Nat.le_of_eq u.symm) (mono (seed j) he)⟩

#print axioms FourPhase.Prefix.Peaks.records
#print axioms FourPhase.Prefix.Peaks.minimum
end FourPhase.Prefix.Peaks
