import CadenceDivisor

/-! Consecutive growths force an endpoint sum of one. -/
namespace Cadence
set_option maxHeartbeats 2600000

/-- q is the outermost opposite sum, h the high incoming carry,
and f indicates whether the addition grows. -/
structure Ends (b : Nat) where
  q : Nat → Nat
  h : Nat → Nat
  f : Nat → Nat
  size : 2 ≤ b
  range : ∀ j, 1 ≤ q j ∧ q j ≤ 2*b-2 ∧ h j ≤ 1
  step : ∀ j, (f j = 0 ∧ q j+h j < b ∧ q (j+1) = 2*q j+h j) ∨
    (f j = 1 ∧ b ≤ q j+h j ∧ q (j+1) = 1 + q j%b)

namespace Ends
variable {b : Nat} (p : Ends b)

theorem grows {j : Nat} (y : p.f j = 1) :
    (p.q j = b-1 ∧ p.q (j+1) = b) ∨
    (b ≤ p.q j ∧ p.q (j+1) = 1 + (p.q j-b)) := by
  have h := p.range j
  have k := p.size
  rcases p.step j with a | a
  · omega
  rcases a with ⟨_,v,e⟩
  by_cases small : p.q j < b
  · rw [Nat.mod_eq_of_lt small] at e
    omega
  · rw [Nat.mod_eq_sub_mod (by omega : p.q j ≥ b),Nat.mod_eq_of_lt (by omega)] at e
    omega

theorem restart {j : Nat} (a : p.f j = 1) (c : p.f (j+1) = 1) :
    ∃ k, p.f k = 1 ∧ p.q (k+1) = 1 := by
  have x := p.grows a
  have y := p.grows c
  have t := p.range j
  have u := p.range (j+1)
  have h := p.size
  by_cases e : p.q (j+1+1) = 1
  · exact ⟨_,c,e⟩
  have g : p.f (j+1+1) = 1 := by
    have := p.step (j+1+1)
    omega
  exact ⟨_,g,by have := p.grows g; omega⟩

/-- If at most m ordinary additions intervene between successive
growths, consecutive growths are impossible above base 2^(m+1). -/
theorem bound {m j : Nat} (gap : ∀ k, p.f k = 1 → ∃ r, r ≤ m ∧ p.f (k+1+r) = 1)
    (a : p.f j = 1) (c : p.f (j+1) = 1) : b ≤ 2^(m+1) := by
  obtain ⟨k,u,h⟩ := p.restart a c
  obtain ⟨r,le,t⟩ := gap k u
  have e (i : Nat) : p.q (k+1+i)+1 ≤ 2^(i+1) := by
    induction i with
    | zero => rw [Nat.add_zero,h]; decide
    | succ i ih =>
      rw [←Nat.add_assoc,Nat.pow_succ _ (i+1)]
      have v := p.range (k+1+i)
      have x := p.step (k+1+i)
      have y := p.grows (j:=k+1+i)
      rcases x with x|x
      · omega
      · have := y x.1
        omega
  have := p.grows t
  exact Nat.le_trans (by have := e r; omega : b ≤ 2^(r+1))
    (Nat.pow_le_pow_right (by decide) (by omega))

end Ends
end Cadence
