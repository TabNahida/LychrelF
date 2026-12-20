import PeakResults
import TileExamples

/-! Sharpness at every prescribed width from 31 onwards. -/
namespace FourPhase.Prefix.Peaks
open Ordinary Orbit

theorem same_hits {m n T : Nat} (e : Tiles.Agrees 10 m n T) (t : Nat) (le : t ≤ T) :
    hit m = hit n ∧ hits m t = hits n t := by
  have u (i : Nat) (h : i ≤ T) : hit (orbit 10 m i) = hit (orbit 10 n i) := by
    unfold hit
    simp only [e i h]
  refine ⟨u 0 (Nat.zero_le _),?_⟩
  induction t with
  | zero => rfl
  | succ t ih => rw [hits,hits.eq_2 n,ih (by omega),u _ le]

theorem room (j : Nat) (hj : 0 < j) (ub : j ≤ 12) :
    0 < time j ∧
    width 10 (orbit 10 (seed j) (time j)) + width 10 (seed j) ≤ 31 ∧
    width 10 (orbit 10 (next (seed j)) (time j-1)) + width 10 (next (seed j)) ≤ 31 := by
  have x : 0 < time j ∧ time j ≤ 53 := by
    have e : j=1 ∨ j=2 ∨ j=3 ∨ j=4 ∨ j=5 ∨ j=6 ∨ j=7 ∨ j=8 ∨ j=9 ∨ j=10 ∨ j=11 ∨ j=12 := by omega
    rcases e with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  have o := shift_orbit (seed j) (time j-1)
  rw [Nat.sub_add_cancel x.1] at o
  rw [←o]
  refine ⟨x.1,?_⟩
  by_cases u : j=6
  · rw [u,show time 6=8 by decide,show seed 6=1000150 by decide,Tiles.steps.2.2]
    simp [Ordinary.width,next,rev,revAcc]
  · rw [show seed j=10000 by simp [seed,u]]
    have v := Tiles.before (b:=10) (n:=10000) (by decide) (by decide) x.2
    rw [Tiles.steps.1] at v
    have a : width 10 88352682264077046228625388 = 26 ∧ width 10 10000 = 5 ∧
        width 10 (next 10000) = 5 := by simp [Ordinary.width,next,rev,revAcc]
    omega

theorem record_width {W : Nat} (space : 31 ≤ W) (j : Nat) (hj : 0 < j) (ub : j ≤ 12) :
    (∃ n, 0 < n ∧ width 10 n=W ∧ hits n (time j)=j) ∧
    (∃ n, 0 < n ∧ width 10 n=W ∧ hit n + hits n (time j-1)=j) := by
  obtain ⟨pos,ex,_⟩ := records j ub
  obtain ⟨x,y,z⟩ := room j hj ub
  obtain ⟨a,pa,wa,ha⟩ := Tiles.every_width (by decide) pos _ _ (Nat.le_trans y space)
  have npos : 0 < next (seed j) := by unfold next; omega
  obtain ⟨b,pb,wb,hb⟩ := Tiles.every_width (by decide) npos _ _ (Nat.le_trans z space)
  obtain ⟨u,v⟩ := same_hits hb _ (Nat.le_refl _)
  refine ⟨⟨a,pa,wa,(same_hits ha _ (Nat.le_refl _)).2.trans ex⟩,b,pb,wb,?_⟩
  rw [u,v,←shift_hits,Nat.sub_add_cancel x,ex]

theorem fixed {d : Nat} {f : Nat → Tree} (ok : Valid d f)
    {W : Nat} (space : 31 ≤ W) (t j : Nat) (hj : 0 < j) (ub : j ≤ 12) :
    ((∃ n, 0 < n ∧ width 10 n=W ∧ j ≤ hits n t) ↔ time j ≤ t) ∧
    ((∃ n, 0 < n ∧ width 10 n=W ∧ j ≤ hit n + hits n t) ↔ time j ≤ t+1) := by
  obtain ⟨⟨a,pa,wa,ha⟩,⟨b,pb,wb,hb⟩⟩ := record_width space j hj ub
  obtain ⟨x,y⟩ := exact_times ok t j ub
  constructor
  · constructor
    · rintro ⟨n,p,_,v⟩
      exact x.mp ⟨n,p,v⟩
    · intro h
      exact ⟨a,pa,wa,Nat.le_trans (Nat.le_of_eq ha.symm) (mono a h)⟩
  · constructor
    · rintro ⟨n,p,_,v⟩
      exact y.mp ⟨n,p,v⟩
    · intro h
      have e := mono b (by omega : time j-1 ≤ t)
      exact ⟨b,pb,wb,by omega⟩

#print axioms FourPhase.Prefix.Peaks.same_hits
#print axioms FourPhase.Prefix.Peaks.record_width
#print axioms FourPhase.Prefix.Peaks.fixed
end FourPhase.Prefix.Peaks
