import SpatialExamples

namespace Spatial
open Middle (width low high pair upper lower next)
open Ordinary (orbit rev)
set_option maxHeartbeats 2000000
set_option maxRecDepth 8192
variable {b : Nat} (hb : 1<b) {a c d e g h i j k m n p q r s t u v w x y z : Nat}

open Guard.Budget (ten lowEq)
open DecimalRead (W O T)

/-- At equal width an entire sum profile fixes the next integer. -/
theorem image (px : 0<x) (py : 0<y) (size : W x=W y) (s : Shares ten x y) : T x=T y := by
  have eq (i : Nat) : pair ten y i=pair ten x i := by
    by_cases z : i<W x
    · exact s _ z
    have q (n : Nat) (h : W n≤i) : pair ten n i=0 := by
      have u := Guard.Budget.zeros n i h
      rw [pair,u.1,u.2]
    rw [q x (by omega),q y (by omega)]
  have carry (i : Nat) : lower ten y i=lower ten x i := by
    induction i with
    | zero => rfl
    | succ i ih => rw [car,car,eq,ih]
  have g : upper ten x 0=upper ten y 0 := by
    simp only [upper,Nat.sub_zero]
    unfold W at size
    exact (show lower ten x (width ten x)=lower ten y (width ten y) by rw [carry,size])
  have l : W (T x)=W (T y) := by
    rw [DecimalRead.gain px,DecimalRead.gain py,DecimalRead.G,DecimalRead.G,g,size]
  have a : Coded.digits ten (T x)=Coded.digits ten (T y) := by
    apply List.ext_getElem l
    intro i h k
    have t : low ten (T y) i=low ten (T x) i := by
      unfold T
      rw [(lowEq y i).2,(lowEq x i).2,eq i,carry]
    apply Fin.ext
    simpa [low,Middle.atPos,h,k] using t.symm
  exact (EndpointGrowth.standard_form ten (T x)).1.symm.trans
    ((congrArg Coded.fromLow a).trans (EndpointGrowth.standard_form ten (T y)).1)

theorem forever (px : 0<x) (py : 0<y) :
    (∀ i, Shares ten (O x i) (O y i)) ↔ Follows ten x y (4*(W y-W x)) := by
  constructor
  · exact fun e i _ => e i
  intro h
  have step : Shares ten x y := h 0 (Nat.zero_le _)
  have size : W x=W y := by
    have q : W y≤W x := by
      by_cases z : W x<W y
      · obtain ⟨i,le,bad⟩ := Follows.finite px py z
        exact False.elim (bad (h i le))
      omega
    by_cases lt : W y<W x
    · have d := step (W x-1) (show W x-1<W x by omega)
      have z := Guard.Budget.zeros y (W x-1) (show W y≤W x-1 by omega)
      have r := mirror ten x (i:=0) (Middle.width_pos ten px)
      rw [Nat.sub_zero] at r
      have v := Middle.outer_pos ten px
      unfold W at d z
      rw [r,pair,z.1,z.2] at d
      omega
    omega
  have a := image px py size step
  intro i
  cases i with
  | zero => exact step
  | succ i =>
    rw [←DecimalRead.along,←DecimalRead.along,a]
    exact fun _ _ => rfl

theorem rigid (px : 0<x) (py : 0<y) (size : W x≤W y)
    (h : Follows ten x y (4*(W y-W x))) : W x=W y ∧ T x=T y := by
  have eq : W x=W y := by
    by_cases z : W x<W y
    · obtain ⟨i,le,bad⟩ := Follows.finite px py z
      exact False.elim (bad (h i le))
    omega
  exact ⟨eq,image px py eq (h 0 (Nat.zero_le _))⟩

end Spatial
