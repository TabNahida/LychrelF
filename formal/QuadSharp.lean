import QuadFilter

/-! A 32-digit strict Lychrel number attaining the nine-round delay. -/
namespace Quaternary
open Coded Middle Shift Slow
set_option maxHeartbeats 8000000
set_option maxRecDepth 8192

def seed := 5496081291824266224

theorem atTwenty : Test base 2 1 (sample 4 2 seed 20) := by
  unfold Test Match
  decide +kernel

theorem waiting : Regime base 2 seed := by
  have early : ∀ i : Fin 20, Held base (sample 4 2 seed i.val) 2 := by
    unfold Held
    decide +kernel
  refine ⟨by decide +kernel,fun i => ?_⟩
  by_cases l : i<20
  · exact early ⟨i,l⟩
  have h := (atTwenty.regime (by decide)).2 (i-20)
  unfold sample at h ⊢
  rw [← sum,show 20*(2+1)+(i-20)*(2+1)=i*(2+1) by omega] at h
  exact h

theorem lowZero (x : Tape) : num 0 (pad x)%64=0 := by
  change ((4*4^(pad x).length+value (pad x))*16+0)%64=0
  rw [pad,frameVal,show (0:Digit).val=0 by rfl];omega

theorem sharp : Lychrel base seed ∧ width base seed=32 ∧
    (∀ i, i<9 → ∀ x, sample 4 2 seed i ≠ num 0 (pad x)) ∧
    (∃ x, sample 4 2 seed 9 = num 0 (pad x)) := by
  have v : ∀ i : Fin 9, sample 4 2 seed i.val % 64=48 := by decide +kernel
  refine ⟨waiting.strict (by decide),by decide +kernel,?_,spread waiting (k:=1) (j:=9) (by decide)⟩
  intro i l x e
  have f := v ⟨i,l⟩
  change sample 4 2 seed i % 64=48 at f
  rw [e,lowZero] at f
  contradiction

#print axioms sharp
end Quaternary
