import HistoryOrbit
import HistoryFront
import HistoryCore

/-! A width-independent obstruction. Every positive integer with both
specified observations has no eleven-step preimage. Its next image has
no twelve-step preimage, even through a different penultimate term. -/
namespace History
open CenterParents CenterTransfer Ordinary
set_option maxHeartbeats 1400000

structure Mark (w x : Nat) : Prop where
  size : proper (w+73+w) x
  outer : front 15 (w+73+w) x = HistoryFront.observed
  inner : full 73 (center w 73 x) = HistoryCore.observed

variable {w x y z d t : Nat}

theorem exclude (h : Mark w x) (z : Nat) : orbit 10 z 11 ≠ x := by
  rintro rfl
  obtain ⟨bs,l,a,b⟩ := history (by decide) h.size
  rw [h.outer] at a
  rw [h.inner] at b
  obtain ⟨rest,rfl⟩ := HistoryFront.result a l
  exact HistoryCore.result b

theorem shared (h : Mark w x) (e : orbit 10 y 1 = orbit 10 x 1) : Mark w y := by
  have f : proper (w+73+w) y := by
    have len : w+73+w=w+69+w+4 := by omega
    have size := h.size
    have tag := h.outer
    rw [len] at size tag ⊢
    unfold HistoryFront.observed at tag
    exact growing size tag y e
  obtain ⟨a,b⟩ := transfer (by decide) f h.size e
  exact ⟨f,a.trans h.outer,b.trans h.inner⟩

theorem ceiling (h : Mark w x) (z : Nat) : orbit 10 z 12 ≠ orbit 10 x 1 := by
  intro e
  exact exclude (shared h (y:=orbit 10 z 11) e) z rfl

theorem jump (x t k : Nat) : orbit 10 x (t+k) = orbit 10 (orbit 10 x t) k := by
  induction k with
  | zero => rfl
  | succ k ih => rw [← Nat.add_assoc,orbit,ih,← orbit]

theorem upper (h : Mark w (orbit 10 x 10)) (e : orbit 10 z d=orbit 10 x 11) :
    d≤11 := by
  by_cases hd : d≤11
  · exact hd
  apply False.elim
  apply ceiling h (orbit 10 z (d-12))
  rw [← jump,show d-12+12=d by omega,e]
  rfl

/-- The given input realizes the longest possible path to every one
of its first eleven outputs, and to itself. -/
theorem maximal (h : Mark w (orbit 10 x 10)) (l : t≤11) (e : orbit 10 z d=orbit 10 x t) :
    d≤t := by
  have f : orbit 10 z (d+(11-t)) = orbit 10 x 11 := by
    rw [jump,e,← jump,show t+(11-t)=11 by omega]
  have := upper h f
  omega

theorem depth (h : Mark w (orbit 10 x 10)) (pos : 0<x) (l : t≤11) :
    (∃ z, 0<z ∧ orbit 10 z t=orbit 10 x t) ∧
    ∀ z d, orbit 10 z d=orbit 10 x t → d≤t :=
  ⟨⟨x,pos,rfl⟩,fun _ _ e => maximal h l e⟩

end History
