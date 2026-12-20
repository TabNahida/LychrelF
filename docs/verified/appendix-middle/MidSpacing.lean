import MidTile

/-! Single nonzero digits at prescribed minimum separations. -/
namespace FourPhase.Middle
open Orbit Prefix Early
def Gaps (d k : Nat) (f : Seq) :=
  (∀ j, f j = 0 ∨ f j = d) ∧
  ∀ i j, f i ≠ 0 → f j ≠ 0 → i < j → i+k ≤ j

variable {d k : Nat} {f : Seq}

theorem read_pattern (d k j : Nat) :
    (d :: List.replicate k 0)[j]?.getD 0 = if j = 0 then d else 0 := by
  cases j with
  | zero => rfl
  | succ j =>
    by_cases h : j < k
    · simp [h]
    · simp [h]

theorem gaps (a : f 0 ≠ 0) (b : ∃ i, ∀ j, i ≤ j → f j = 0) :
    Blocks (d :: List.replicate k 0) f ↔ Gaps d (k+1) f := by
  classical
  have q : (d :: List.replicate k 0).length = k+1 := by simp
  have l : 0 < (d :: List.replicate k 0).length := by omega
  constructor
  · intro h
    obtain ⟨s,i,_,r,w⟩ := from_blocks l h
    have m (j : Nat) : f j = if s j then d else 0 := by
      obtain ⟨t,u⟩ := latest i j
      rw [w _ _ u,read_pattern]
      by_cases x : s j
      · have e := unique_last u (show Last s j j from ⟨x,Nat.le_refl _,fun _ _ _ => by omega⟩)
        simp [x,e]
      · have t0 : j-t ≠ 0 := by
          have t1 := u.2.1
          have : j ≠ t := fun e => x (e.symm ▸ u.1)
          omega
        simp [x,t0]
    have z (j : Nat) (p : f j ≠ 0) : s j := by
      by_cases u : s j
      · exact u
      · simp [m j,u] at p
    refine ⟨fun j => ?_,fun i j x y l => by rw [← q]; exact r _ _ (z _ x) (z _ y) l⟩
    rw [m]; split <;> simp
  · rintro ⟨u,v⟩
    apply to_blocks l
    obtain ⟨i,t⟩ := b
    refine ⟨fun j => f j ≠ 0,a,⟨i,fun j h => by dsimp only; rw [t _ h]; simp⟩,?_,?_⟩
    · rw [q]; exact v
    · intro j i last
      rw [read_pattern]
      split
      · have h : i=j := by have := last.2.1; omega
        rw [← h]
        exact (u i).resolve_left last.1
      · have h := last.2.2 j (by omega) (Nat.le_refl _)
        exact Classical.byContradiction h

theorem spaced {n : Nat} (p : 0 < n) (a : hit n = 1) (d k : Nat) :
    Blocks (d :: List.replicate k 0) (x n) ↔ Gaps d (k+1) (x n) := by
  have u : x n 0 ≠ 0 := by rw [symmetric a]; exact Nat.ne_of_gt (leading p)
  exact gaps u ⟨size n,fun j h => padded _ _ h⟩

#print axioms FourPhase.Middle.gaps
#print axioms FourPhase.Middle.spaced
end FourPhase.Middle
