import Spacing

namespace DecimalRead.Template.Spacing
set_option maxHeartbeats 0
set_option maxRecDepth 8192

theorem fourth : Survey 100119553 7 ∧ hit 100119553 3 ∧ O 100119553 4=8944444498 := by
  refine ⟨⟨by decide,by decide +kernel,?_⟩,?_⟩
  · intro t h
    refine ⟨7-t,by omega,by omega,by omega,?_⟩
    rw [Nat.add_sub_of_le (by omega)]
    decide +kernel
  unfold hit
  decide +kernel

theorem eight : Survey 17832199996 11 ∧ hit 17832199996 7 ∧ O 17832199996 8=89446611664498 := by
  refine ⟨⟨by decide,by decide +kernel,?_⟩,?_⟩
  · intro t h
    refine ⟨11-t,by omega,by omega,by omega,?_⟩
    rw [Nat.add_sub_of_le (by omega)]
    decide +kernel
  unfold hit
  decide +kernel

theorem nine : Survey 79049399899 12 ∧ hit 79049399899 8 ∧ O 79049399899 9=894410484014498 := by
  refine ⟨⟨by decide,by decide +kernel,?_⟩,?_⟩
  · intro t h
    refine ⟨12-t,by omega,by omega,by omega,?_⟩
    rw [Nat.add_sub_of_le (by omega)]
    decide +kernel
  unfold hit
  decide +kernel

theorem tenth : Survey 100041996497 13 ∧ hit 100041996497 9 ∧
    O 100041996497 10 = 8944775555774498 := by
  refine ⟨⟨by decide,by decide +kernel,?_⟩,?_⟩
  · intro t h
    by_cases a : t=0
    · subst t
      exact ⟨2,by decide,by decide,by decide,by decide +kernel⟩
    refine ⟨13-t,by omega,by omega,by omega,?_⟩
    rw [Nat.add_sub_of_le (by omega)]
    decide +kernel
  unfold hit
  decide +kernel

/-- At thirteen both endpoint labels are diamonds but the predicted
phase and one of the growth bits are already wrong. -/
theorem thirteen :
    idAt 140479597 = 2 ∧ idAt (O 140479597 13) = 6 ∧ tick 2 13 = 7 ∧
    G (O 140479597 11) = 0 ∧ gainBit (tick 2 11) = 1 := by decide +kernel

end DecimalRead.Template.Spacing
