import SpatialClock

namespace Spatial
open Middle (width low high pair upper lower next)
open Ordinary (orbit rev)
set_option maxHeartbeats 2000000
set_option maxRecDepth 8192
variable {b : Nat} (hb : 1<b) {a c d e g h i j k m n p q r s t u v w x y z : Nat}

open Guard.Budget (ten)
open DecimalRead (A G W O T)

/-- An odd number of rows of length p followed by one digit need not have
a central pair in the first phase. An even number always does. -/
theorem centre (h : Period ten x p) (size : W x = i*p+i*p+1) : A x ≠ 1 := by
  have fit : i*p<width ten x := by unfold W at size;omega
  have z := Period.multiple ten h i (i:=0) (by omega)
  rw [Nat.zero_add,pair,Guard.mirror ten x fit,
    show width ten x-1-i*p=i*p by unfold W at size;omega] at z
  unfold A
  omega

theorem aligned (px : 0<x) (size : W y=W x+p) (d : 0<p) (match0 : Shares ten x y)
    (shape : W x=k*p+1) : A x ≠ 1 := by
  have yper := Shares.period ten match0 size d
  have xper : Period ten x p := by
    refine ⟨d,?_⟩
    unfold W at size
    intro i hi
    rw [←match0 _ hi,←match0 _ (by omega),yper.2 i (by omega)]
  by_cases ev : k%2=0
  · apply centre xper (i:=k/2)
    rw [←Nat.add_mul,show k/2+k/2=k by omega,shape]
  have u : A y=A x := match0 0 (Middle.width_pos ten px)
  rw [←u]
  apply centre yper (i:=k/2+1)
  rw [←Nat.add_mul,show k/2+1+(k/2+1)=k+1 by omega,Nat.succ_mul]
  omega

theorem Follows.limit (px : 0<x) (py : 0<y) (size : W y=W x+p) (d : 0<p)
    (h : Follows ten x y t) : t<4*p := by
  have a := rate px t
  have c := credit_le (A x)
  let k := (W x-1)/p
  let r := (W x-1)%p
  have rlo : 0<W x := Middle.width_pos ten px
  have rhi : r<p := Nat.mod_lt _ d
  have part : W x=k*p+r+1 := by
    have u := Nat.mod_add_div (W x-1) p
    rw [Nat.mul_comm] at u
    unfold k r
    omega
  have endcap : W (O x t)≤(k+1)*p := Follows.wall ten (by decide) px py size d h
    (Nat.dvd_mul_left _ _) (show W x≤(k+1)*p by rw [Nat.succ_mul];omega)
  rw [Nat.succ_mul] at endcap
  by_cases zero : r=0
  · have m := aligned px size d (h 0 (Nat.zero_le _)) (k:=k) (by omega)
    have u := DecimalRead.sumPos px
    omega
  omega

theorem Follows.finite (px : 0<x) (py : 0<y) (size : W x<W y) :
    ∃ i, i≤4*(W y-W x) ∧ ¬Shares ten (O x i) (O y i) := by
  apply Classical.byContradiction
  intro f
  have e : Follows ten x y (4*(W y-W x)) := by
    intro i hi
    apply Classical.byContradiction
    exact fun z => f ⟨i,hi,z⟩
  have := Follows.limit px py (p:=W y-W x) (by omega) (by omega) e
  omega

end Spatial
