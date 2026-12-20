import TileMany

/-! Two decimal traces that are replicated at prescribed widths. -/
namespace Ordinary.Tiles

set_option maxRecDepth 40000
set_option maxHeartbeats 54000000

theorem steps :
    orbit 10 10000 53 = 88352682264077046228625388 ∧
    orbit 10 10000 18 = 36568886563 ∧ orbit 10 1000150 8 = 88888888 := by
  simp [orbit,rev,revAcc]

theorem witnesses {W : Nat} (space : 31 ≤ W) :
    (∃ x, 0 < x ∧ width 10 x=W ∧ Agrees 10 x 10000 53) ∧
    (∃ x, 0 < x ∧ width 10 x=W ∧ Agrees 10 x 1000150 8) := by
  constructor
  · apply every_width (by decide) (by decide)
    rw [steps.1]
    exact Nat.le_trans (by simp [width] : _ ≤ 31) space
  · apply every_width (by decide) (by decide)
    rw [steps.2.2]
    exact Nat.le_trans (by simp [width] : _ ≤ 31) space

theorem decimal {m W : Nat} (space : 54*m+31 ≤ W) :
    ∃ v : (Fin m → Fin 2) → Nat, Separated v ∧
       ∀ x, 0 < v x ∧ width 10 (v x)=W ∧ Agrees 10 (v x) 10000 53 := by
  apply many (k:=26) (by decide) (by decide)
  · rw [steps.1]; simp [width]
  · simp [width]; omega

#print axioms Ordinary.Tiles.steps
#print axioms Ordinary.Tiles.witnesses
#print axioms Ordinary.Tiles.decimal
end Ordinary.Tiles
