import RimDrift

/-! A short prefix suffices even when no cut is known to repeat. -/
namespace Rim
set_option maxHeartbeats 6500000

/-- The true value is 6F / (2K-g), up to explicitly bounded error. -/
def Fits (b g F K : Int) : Prop :=
  -g*(b+3) ≤ (b-1)*(2*K-g)-6*F ∧ (b-1)*(2*K-g)-6*F ≤ g*(b+3)

section
variable {g b m F K : Int}

theorem large (gb : 0 < g) (hb : 5 ≤ b) (h : Fits b g F K)
    (size : F ≤ -(g*(m+1)) ∨ g*(m+1) ≤ F) (prec : b*b ≤ 2*m) :
    2*K-g < -g*(2*b+7) ∨ g*(2*b+7) < 2*K-g := by
  have s : 0 ≤ (b-3)*(b-3) := Int.mul_nonneg (by omega) (by omega)
  have p : (b+3)+(b-1)*(2*b+7) < 6*(m+1) := by grind
  have a := Int.mul_lt_mul_of_pos_left p gb
  have b1 : 0 ≤ b-1 := by omega
  unfold Fits at h
  by_cases e : 2*K-g < -g*(2*b+7)
  · exact .inl e
  right
  by_cases t : g*(2*b+7) < 2*K-g
  · exact t
  have u := Int.mul_le_mul_of_nonneg_left (Int.le_of_not_gt e) b1
  have v := Int.mul_le_mul_of_nonneg_left (Int.le_of_not_gt t) b1
  grind

theorem unique (hb : 5 ≤ b) (gb : 0 < g) (h : Fits b g F K)
    (big : 2*K-g < -g*(2*b+7) ∨ g*(2*b+7) < 2*K-g)
    {c : Int} (a : Fits c g F K) : c = b := by
  unfold Fits at *
  by_cases e : b = c
  · exact e.symm
  by_cases t : b < c
  · have p : 1 ≤ c-b := by omega
    have h1 := Int.mul_nonneg (Int.le_of_lt gb) (show 0 ≤ (c-b-1)*(2*b+6) from
      Int.mul_nonneg (by omega) (by omega))
    rcases big with l|r
    · have := Int.mul_lt_mul_of_pos_left l (show 0 < c-b by omega)
      grind
    · have := Int.mul_lt_mul_of_pos_left r (show 0 < c-b by omega)
      grind
  · have p : 1 ≤ b-c := by omega
    have h1 := Int.mul_nonneg (Int.le_of_lt gb) (show 0 ≤ (b-c-1)*(2*b+8) from
      Int.mul_nonneg (by omega) (by omega))
    rcases big with l|r
    · have := Int.mul_lt_mul_of_pos_left l (show 0 < b-c by omega)
      grind
    · have := Int.mul_lt_mul_of_pos_left r (show 0 < b-c by omega)
      grind

end

namespace Panel
variable {b : Int} {g : Nat} (z : Panel b g)

theorem fits (k : Nat) (hk : k ≤ z.len) : Fits b g (z.tally k) (z.coeff k) := by
  have e := z.total k hk
  have h := z.corridor k hk
  unfold Fits
  grind

theorem short (j : Nat) (hj : j+3 ≤ z.len) (p : b*b ≤ 2*2^j) (c : Int)
    (h : Fits c g (z.tally (j+3)) (z.coeff (j+3))) : c = b := by
  have pos : 0 < (g:Int) := by have := z.count; omega
  have f := z.fits (j+3) hj
  exact Rim.unique z.size pos f (large pos z.size f (z.grow j hj) p) h

end Panel
end Rim
