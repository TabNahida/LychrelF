import PeakWidth
import PeakCheck

/-! Unconditional record bounds and attaining examples. -/
namespace FourPhase.Prefix.Peaks
open Ordinary Orbit

theorem earliest (t j : Nat) (ub : j ≤ 12) :
    ((∃ n, 0 < n ∧ j ≤ hits n t) ↔ time j ≤ t) ∧
    ((∃ n, 0 < n ∧ j ≤ hit n + hits n t) ↔ time j ≤ t+1) :=
  exact_times checked t j ub

theorem prescribed {W : Nat} (space : 31 ≤ W) (t j : Nat) (hj : 0 < j) (ub : j ≤ 12) :
    ((∃ n, 0 < n ∧ width 10 n=W ∧ j ≤ hits n t) ↔ time j ≤ t) ∧
    ((∃ n, 0 < n ∧ width 10 n=W ∧ j ≤ hit n + hits n t) ↔ time j ≤ t+1) :=
  fixed checked space t j hj ub

theorem every_segment {n : Nat} (pos : 0 < n) (s t j : Nat) (hj : j ≤ 12)
    (att : hits n s + j ≤ hits n (s+t)) : time j ≤ t :=
  segment checked pos s t j hj att

theorem record_53 {n : Nat} (pos : 0 < n) (s : Nat) :
    hits n (s+52) ≤ hits n s + 11 ∧ hits n 53 ≤ 12 ∧
    hit n + hits n 51 ≤ 11 ∧ hit n + hits n 52 ≤ 12 ∧
    hits 10000 52 = 11 ∧ hits 10000 53 = 12 ∧
    hit 10001 + hits 10001 51 = 11 ∧ hit 10001 + hits 10001 52 = 12 :=
  twelve checked pos s

#print axioms FourPhase.Prefix.Peaks.earliest
#print axioms FourPhase.Prefix.Peaks.prescribed
#print axioms FourPhase.Prefix.Peaks.every_segment
#print axioms FourPhase.Prefix.Peaks.record_53
end FourPhase.Prefix.Peaks
