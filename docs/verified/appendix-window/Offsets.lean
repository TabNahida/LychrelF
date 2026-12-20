import OffsetPlan

/-! All first positive hits through time m+7, with u = 2^m < b < 2*u. -/
namespace Offsets
open AffineAudit PowerBases PowerAncestors Ordinary Earliest VanLandingham

variable {m b u n t j k v w : Nat}

theorem all_pairs (pv : 0 < v) (pw : 0 < w) (even : (v+w)%2 = 0) :
    claim v w := by
  by_cases odd : v%2 = 1
  · have h := cover leaf verified1 (v/2) (w/2)
    simpa only [Form.eval,show 1+2*(v/2)+0*(w/2) = v by omega,
      show 1+0*(v/2)+2*(w/2) = w by omega] using h
  · have h := cover leaf verified2 (v/2-1) (w/2-1)
    simpa only [Form.eval,show 2+2*(v/2-1)+0*(w/2-1) = v by omega,
      show 2+0*(v/2-1)+2*(w/2-1) = w by omega] using h

theorem tail (power : u = 2^m) (lo : u < b) (hi : b < 2*u) :
    through b (orbit b (target b) (m+1)) (index (b-u) (2*u-b)) 6 := by
  obtain ⟨t,even⟩ := even_scale power lo hi
  have h := all_pairs (v:=b-u) (w:=2*u-b) (by omega) (by omega) (by omega)
  unfold claim at h
  dsimp only at h
  rw [show b-u+(2*u-b) = u by omega,show u+(b-u) = b by omega] at h
  rw [top power lo hi]
  exact h

theorem identify (power : u = 2^m) (lo : u < b) (hi : b < 2*u)
    (bound : j ≤ m+7) (info : through b (orbit b (target b) (m+1)) k 6) :
    First b (target b) j ↔ j = m+1+k := by
  have hb : 1 < b := by omega
  have eq (i) := append_at hb (rfl : orbit b (target b) (m+1) = _) i
  obtain ⟨early,hit⟩ := info
  constructor
  · rintro ⟨_,pal,clear⟩
    by_cases small : j < m+1
    · exact False.elim (before power lo hi (by omega) pal)
    obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le (by omega : m+1 ≤ j)
    rw [eq] at pal
    by_cases lt : i < k
    · exact False.elim (early i lt (by omega) pal)
    by_cases gt : k < i
    · apply False.elim
      apply clear (m+1+k) (by omega) (by omega)
      rw [eq]
      exact hit (by omega)
    omega
  · rintro rfl
    refine ⟨by omega,by rw [eq]; exact hit (by omega),?_⟩
    intro i _ lt
    by_cases small : i < m+1
    · exact before power lo hi (by omega)
    obtain ⟨s,rfl⟩ := Nat.exists_eq_add_of_le (by omega : m+1 ≤ i)
    rw [eq]
    exact early _ (by omega) (by omega)

/-- Only three cases are possible through m+6. This concerns A itself. -/
theorem first_iff (power : u = 2^m) (lo : u < b) (hi : b < 2*u)
    (bound : j ≤ m+6) :
    First b (target b) j ↔
      (j = m+3 ∧ 4*u+2 ≤ 3*b ∧ 2*b ≤ 3*u) ∨
      (j = m+5 ∧ u = 4 ∧ b = 5) ∨
      (j = m+6 ∧ 5*b = 8*u+3) := by
  rw [identify power lo hi (by omega : j ≤ m+7) (tail power lo hi)]
  unfold index initialIndex
  dsimp only
  repeat' first | omega | split

theorem no_four (power : u = 2^m) (lo : u < b) (hi : b < 2*u) :
    ¬ First b (target b) (m+4) := by
  rw [first_iff power lo hi (by omega)]
  omega

theorem at_five (power : u = 2^m) (lo : u < b) (hi : b < 2*u) :
    First b (target b) (m+5) ↔ u = 4 ∧ b = 5 := by
  rw [first_iff power lo hi (by omega)]
  omega

theorem at_six (power : u = 2^m) (lo : u < b) (hi : b < 2*u) :
    First b (target b) (m+6) ↔ 5*b = 8*u+3 := by
  rw [first_iff power lo hi (by omega)]
  omega

theorem power_mod (m : Nat) : 2^m%5 = 2^(m%4)%5 := by
  calc
    _ = 2^(m%4 + 4*(m/4)) % 5 := by rw [Nat.mod_add_div]
    _ = _ := by
      rw [Nat.pow_add,Nat.pow_mul,Nat.mul_mod,Nat.pow_mod (2^4),show 2^4%5=1 by decide,
          Nat.one_pow]
      simp

/-- Each m equal to 2 modulo 4 gives exactly one extra base. -/
theorem six_exists (m : Nat) :
    (∃ b, 2^m < b ∧ b < 2*2^m ∧ First b (target b) (m+6)) ↔ m%4 = 2 := by
  have residues : 2^m%5 = 4 ↔ m%4 = 2 := by
    rw [power_mod m]
    have r : m%4 = 0 ∨ m%4 = 1 ∨ m%4 = 2 ∨ m%4 = 3 := by omega
    rcases r with r|r|r|r <;> rw [r] <;> decide
  constructor
  · rintro ⟨b,lo,hi,first⟩
    have eq := (at_six rfl lo hi).mp first
    apply residues.mp
    omega
  · intro eq
    have r := residues.mpr eq
    have val : 5*((8*2^m+3)/5) = 8*2^m+3 := by omega
    refine ⟨(8*2^m+3)/5,by omega,by omega,?_⟩
    exact (at_six rfl (by omega) (by omega)).mpr val

theorem even_window (power : u = 2^m) (lo : u < b) (hi : b < 2*u)
    (even : b%2 = 0) (pos : 0 < n) (meet : orbit b n t = target b)
    (bound : j ≤ t+(m+6)) :
    First b n j ↔ j = t+(m+3) ∧ 4*u+2 ≤ 3*b ∧ 2*b ≤ 3*u := by
  have hb : 1 < b := by omega
  constructor
  · rintro ⟨pj,pal,early⟩
    have layer := (even_ancestors hb even pos t).mp (meet.trans (start_value b))
    by_cases before : j ≤ t
    · exact False.elim (safe_before hb even layer pj before pal)
    obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le (by omega : t ≤ j)
    have f : First b (target b) i := by
      refine ⟨by omega,by rw [← append_at hb meet]; exact pal,?_⟩
      intro s _ lt
      rw [← append_at hb meet]
      exact early _ (by omega) (by omega)
    have := (first_iff power lo hi (by omega : i ≤ m+6)).mp f
    omega
  · rintro ⟨rfl,band⟩
    exact (even_first_iff power lo hi even pos meet).mpr band


theorem scale_mod_three (m : Nat) : 2^m%3 = 1 ∨ 2^m%3 = 2 := by
  induction m with
  | zero => decide
  | succ m ih => rw [Nat.pow_succ]; omega

theorem not_fourteen (m : Nat) : 2^m ≠ 14 := by
  by_cases h : m < 4
  · have le := Nat.pow_le_pow_right (by decide : 0 < 2) (show m ≤ 3 by omega)
    omega
  · have le := Nat.pow_le_pow_right (by decide : 0 < 2) (show 4 ≤ m by omega)
    omega

/-- The three types of first hit at offset seven. -/
def seventh (u b : Nat) :=
  (u = 8 ∧ b = 10) ∨ 9*b = 16*u+5 ∨
    (u+3 ≤ b ∧ 48*u+26 ≤ 43*b ∧ 8*b ≤ 9*u+4)

theorem at_seven (power : u = 2^m) (lo : u < b) (hi : b < 2*u) :
    First b (target b) (m+7) ↔ seventh u b := by
  have h := scale_mod_three m
  have n := not_fourteen m
  have eq : lastCase (b-u) (2*u-b) ↔ seventh u b := by
    unfold lastCase seventh
    omega
  rw [identify power lo hi (by omega : m+7 ≤ m+7) (tail power lo hi),← eq]
  unfold index initialIndex lastCase
  dsimp only
  repeat' first | omega | split

theorem full_window (power : u = 2^m) (lo : u < b) (hi : b < 2*u)
    (bound : j ≤ m+7) :
    First b (target b) j ↔
      (j = m+3 ∧ 4*u+2 ≤ 3*b ∧ 2*b ≤ 3*u) ∨
      (j = m+5 ∧ u = 4 ∧ b = 5) ∨
      (j = m+6 ∧ 5*b = 8*u+3) ∨ (j = m+7 ∧ seventh u b) := by
  by_cases low : j ≤ m+6
  · rw [first_iff power lo hi low]; omega
  rw [show j = m+7 by omega,at_seven power lo hi]
  by_cases h : seventh u b <;> simp [h] <;> omega

theorem even_full_window (power : u = 2^m) (lo : u < b) (hi : b < 2*u)
    (even : b%2 = 0) (pos : 0 < n) (meet : orbit b n t = target b)
    (bound : j ≤ t+(m+7)) :
    First b n j ↔
      (j = t+(m+3) ∧ 4*u+2 ≤ 3*b ∧ 2*b ≤ 3*u) ∨
      (j = t+(m+7) ∧ seventh u b) := by
  have hb : 1 < b := by omega
  by_cases low : j ≤ t+(m+6)
  · rw [even_window power lo hi even pos meet low]
    omega
  rw [show j = t+(m+7) by omega]
  have iff : First b n (t+(m+7)) ↔ seventh u b := by
    rw [← at_seven power lo hi]
    constructor
    · rintro ⟨_,pal,early⟩
      rw [append_at hb meet] at pal
      refine ⟨by omega,pal,?_⟩
      intro s pos lt
      rw [← append_at hb meet]
      exact early _ (by omega) (by omega)
    · exact first_after hb even pos meet
  rw [iff]
  by_cases h : seventh u b <;> simp [h] <;> omega

theorem decimal (pos : 0 < n) (meet : orbit 10 n t = 1098900) :
    First 10 n (t+10) := by
  have hit : orbit 10 n t = target 10 := meet
  exact (even_full_window (u:=8) (m:=3) (by decide) (by decide) (by decide)
    (by decide) pos hit (by omega : t+10 ≤ t+(3+7))).mpr
    (Or.inr ⟨rfl,Or.inl ⟨rfl,rfl⟩⟩)
#print axioms Offsets.verified1
#print axioms Offsets.verified2
#print axioms Offsets.all_pairs
#print axioms Offsets.first_iff
#print axioms Offsets.no_four
#print axioms Offsets.at_five
#print axioms Offsets.at_six
#print axioms Offsets.six_exists
#print axioms Offsets.even_window

#print axioms Offsets.at_seven
#print axioms Offsets.full_window
#print axioms Offsets.even_full_window
#print axioms Offsets.decimal
end Offsets
