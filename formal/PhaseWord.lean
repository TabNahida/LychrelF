import PhaseSignal

/-! Reduced denominator of a prescribed binary word. Moving the first
change inward any number of layers wordGaps at most one extra D
beyond the ordinary factor D per layer. -/
namespace Cadence.Uniform
open Arithmetic
set_option maxHeartbeats 4600000
variable {a g d j l t n q p r : Nat} {m : Int} {F : Flow a g d m}

def reducedOrder (n : Nat) (z : Int) : Nat := n / n.gcd z.natAbs

theorem reduce_iff (pn : 0<n) (z : Int) (r : Nat) :
    reducedOrder n z ∣ r ↔ (n:Int) ∣ (r:Int)*z := by
  rw [←Int.natAbs_dvd_natAbs,Int.natAbs_mul,Int.natAbs_natCast,Int.natAbs_natCast]
  let c := n.gcd z.natAbs
  have pc := Nat.gcd_pos_of_pos_left z.natAbs pn
  have left : c*(n/c)=n := Nat.mul_div_cancel' (Nat.gcd_dvd_left ..)
  have right : c*(z.natAbs/c)=z.natAbs := Nat.mul_div_cancel' (Nat.gcd_dvd_right ..)
  constructor
  · intro d
    have h := Nat.mul_dvd_mul_left c (Nat.dvd_mul_right_of_dvd d (z.natAbs/c))
    change c*(n/c) ∣ _ at h
    rw [left,Nat.mul_left_comm,right] at h
    exact h
  · intro d
    have h : c*(n/c) ∣ c*(r*(z.natAbs/c)) := by rw [left,Nat.mul_left_comm,right]; exact d
    exact (Nat.coprime_div_gcd_div_gcd pc).dvd_of_dvd_mul_right
      (Nat.dvd_of_mul_dvd_mul_left pc h)

def wordRatio (a g j : Nat) (f : Nat → Int) := reducedOrder (span a g) (signal a g j f)
def wordGap (a g j : Nat) (f : Nat → Int) := (a-1)^j*wordRatio a g j f

theorem wordRatioPos (pa : 1<a) (pg : 0<g) (j : Nat) (f : Nat → Int) : 0<wordRatio a g j f := by
  have pn := spanPos pa pg
  exact Nat.div_pos (Nat.gcd_le_left _ pn) (Nat.gcd_pos_of_pos_left _ pn)

theorem wordGapPos (pa : 1<a) (pg : 0<g) (j : Nat) (f : Nat → Int) : 0<wordGap a g j f :=
  Nat.mul_pos (Nat.pow_pos (by omega)) (wordRatioPos pa pg j f)

theorem later (pa : 1<a) (pg : 0<g) (jl : j≤l) (f : Nat → Int) :
    wordRatio a g l f ∣ (a-1)*wordRatio a g j f := by
  have pn := spanPos pa pg
  let r := wordRatio a g j f
  obtain ⟨k,h⟩ := (reduce_iff pn (signal a g j f) r).mp (Nat.dvd_refl _)
  apply (reduce_iff pn (signal a g l f) _).mpr
  obtain ⟨t,e⟩ := Nat.exists_eq_add_of_le jl
  subst l
  let u : Int := ((a-1:Nat):Int)^t
  refine ⟨((a-1:Nat):Int)*u*k+r*((-1)^(j+t)-u*(-1)^j),?_⟩
  change (((a-1)*r:Nat):Int)*_ = _
  unfold signal at h ⊢
  rw [seriesProduct pa,Int.natCast_mul] at h
  rw [seriesProduct pa,Int.natCast_mul,Int.natCast_mul,Int.pow_add]
  unfold u
  grind

namespace Rail
variable (v : Rail F)

theorem wordRatioTest (dep : j<d) (pos : 0<j) (turn : F.Turn j 1) (r : Nat) :
    wordRatio a g j (v.f j) ∣ r ↔ m ∣ ((a-1:Nat):Int)^j*r*F.x (j+1) 0 := by
  obtain ⟨z,h⟩ := v.equation dep pos turn
  have pn := spanPos F.base F.groups
  rw [wordRatio,reduce_iff pn]
  generalize span a g=n at h pn ⊢
  generalize ((a-1:Nat):Int)^j=u at h ⊢
  generalize signal a g j (v.f j)=s at h ⊢
  have pm := F.pos
  constructor
  · rintro ⟨t,ht⟩
    refine ⟨r*z+t,?_⟩
    apply Int.eq_of_mul_eq_mul_left (show (n:Int)≠0 by omega)
    rw [show (n:Int)*(u*r*F.x (j+1) 0)=r*(n*(u*F.x (j+1) 0)) from by grind,h]
    grind
  · rintro ⟨t,ht⟩
    refine ⟨t-r*z,?_⟩
    apply Int.eq_of_mul_eq_mul_left (show m≠0 by omega)
    have k := congrArg (fun a : Int => r*a) h
    grind

end Rail
end Cadence.Uniform
