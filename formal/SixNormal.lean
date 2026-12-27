import SixColumns

/-! Six-place shifts whose units digit is nonzero force a zero
leading carry bit throughout all the pre-final carry words. -/
namespace SmallShift.Six
open Shift
set_option maxHeartbeats 3800000
variable {b m k a c e f h w H J R y z : Nat}
variable (v : Six b m k a c w e f h H J R y z)
include v

theorem aligned (two : 2≤k) : e=h ∧ H+2=k+f ∧ a=w := by
  have eq := v.size
  have lo := v.big
  have len := v.digit
  have t := v.top
  have o := v.out
  have u := v.u
  have g := v.v
  have l := v.l
  have a1 := Nat.mul_le_mul_right k lo
  have a2 := Nat.mul_le_mul_left m two
  have same : e=h ∧ H+2=k+f := by
    rcases (show e=0 ∨ e=1 by omega) with i|i <;>
      rcases (show h=0 ∨ h=1 by omega) with j|j <;>
      rw [i] at t <;> rw [j] at o <;>
      simp only [Nat.mul_zero,Nat.mul_one] at t o <;> omega
  refine ⟨same.1,same.2,?_⟩
  have mg := Nat.mul_le_mul_left m (show 2+(k-2)≤k by omega)
  rw [Nat.mul_add] at mg
  have add := Nat.mul_le_mul_right (k-2) lo
  have limit : k+m<b+2 := by omega
  rcases paired v.edge rfl (by omega) with q|q|q
  · exact q
  all_goals
    rcases (show h=0 ∨ h=1 by omega) with j|j <;> rw [j] at o <;>
      simp only [Nat.mul_zero,Nat.mul_one] at o <;> omega

theorem equation (two : 2≤k) :
    R+2*b*c+2*m*(1+e-f)+2=b*(1+e-f)+2*b*a+k+e := by
  obtain ⟨i,j,p⟩ := v.aligned two
  have t := v.partialSum
  have e1 := v.out
  have e2 := v.endSum
  have e3 := v.middle
  have ne := v.adjacent
  have size := v.size
  have a1 := congrArg (m*·) j
  have a2 := congrArg (m*·) ne
  have q := v.v
  have g : 1+e-f+f=1+e := by omega
  have ab := congrArg (b*·) g
  have al := congrArg (m*·) g
  rw [←i] at e1 e2 a2
  rw [←p] at t e3
  rw [Nat.mul_assoc 2 b c,Nat.mul_assoc 2 b a,Nat.mul_assoc 2 m]
  simp only [Nat.mul_add,Nat.mul_one] at a1 a2 ab al t e3
  omega

theorem uniform (two : 2≤k) : a=c := by
  have eq := v.equation two
  have base := v.size
  have lo := v.big
  have ew := v.u
  have ft := v.v
  have rt := v.near
  have a1 := Nat.mul_le_mul_right k lo
  have a2 := Nat.mul_le_mul_left m two
  have lim : k≤b := by omega
  have bound : 2*m*(1+e-f)≤b*(1+e-f) := Nat.mul_le_mul_right _ (by omega)
  rcases Nat.lt_trichotomy c a with h|h|h
  · have h' := Nat.mul_le_mul_left (2*b) (show c+1≤a by omega)
    rw [Nat.mul_add,Nat.mul_one] at h'
    omega
  · exact h.symm
  have h' := Nat.mul_le_mul_left (2*b) (show a+1≤c by omega)
  rw [Nat.mul_add,Nat.mul_one] at h'
  have tag : 1+e-f=2 := by
    by_cases m : 1+e-f≤1
    · have h := Nat.mul_le_mul_left b m
      rw [Nat.mul_one] at h
      omega
    omega
  rw [tag] at eq
  have e1 : e=1 := by omega
  have above := Nat.mul_le_mul_left m (show e+R+4*m≤k by omega)
  rw [Nat.mul_add] at above
  have force : b≤y := by
    have top := v.top
    rw [e1,Nat.mul_one] at top
    have o := v.out
    have ix := (v.aligned two).1
    rw [←ix,e1,Nat.mul_one] at o
    omega
  have pp := v.partialSum
  have cc := v.center
  have g := Nat.mul_le_mul_left m (show 1≤4*m by omega)
  rw [Nat.mul_one] at g
  omega

theorem half (two : 2≤k) : 2*a<m := by
  obtain ⟨same,h,z⟩ := v.aligned two
  have p := v.partialSum
  have eq := v.out
  have high := v.near
  have bit := v.u
  have ct := v.center
  have low := v.big
  have sz := v.size
  have mg := Nat.mul_le_mul_left m two
  have a0 := Nat.mul_le_mul_left m (show R+1≤b by omega)
  rw [Nat.mul_add,Nat.mul_one,Nat.mul_comm m b] at a0
  rw [←same] at eq
  rw [←z,show a+a=2*a by omega,Nat.mul_add m] at p
  by_cases bad : m≤2*a
  · have t := Nat.mul_le_mul_left b bad
    rcases (show e=0 ∨ e=1 by omega) with q|q <;>
      rw [q] at eq p <;> simp only [Nat.mul_zero,Nat.mul_one] at eq p <;> omega
  omega

end SmallShift.Six
