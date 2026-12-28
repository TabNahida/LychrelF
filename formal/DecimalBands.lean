import DecimalSweep
import MarkerRun
import DecimalMass

/-!
The two small sums flanking a run of nines ensure that both three-pair
fronts start with a nonmaximal pair. The first image has lost at most
one position to the width change.
-/
namespace DecimalTypical
open Middle (width low high lower upper pair next)
open Ordinary (orbit rev)
variable {x a L : Nat}

theorem zone_start (r : Marker.Run ten x a L)
    (l : 2 ≤ a) (h : a+L+4 ≤ width ten x) :
    let y := next 10 x
    Zone y (a+1+gain x) (width ten y-(a+L+1)) := by
  have p : 0 < x := Middle.positive ten (by omega)
  have w : width ten (next 10 x) = width ten x+gain x := (Middle.grows ten x p).1
  have left : pair ten (next 10 x) (a+gain x) < 18 := by
    have e := (small_high (x:=x) (i:=a) (by omega)).1
    rw [Marker.Run.to_right ten r (by omega) (by omega)] at e
    have := r.left
    have : low ten (next 10 x) (a+gain x) < 10 := Middle.small ten _ _
    unfold pair
    omega
  have right : pair ten (next 10 x) (a+L+1) < 18 := by
    have e := (small_low x (a+L+1)).1
    rw [Marker.Run.to_left ten r (by omega) (by omega)] at e
    have := r.right
    have : high ten (next 10 x) (a+L+1) < 10 := Middle.small ten _ _
    unfold pair
    omega
  refine ⟨by omega,by omega,⟨?_,peek _ _,peek _ _⟩,⟨?_,peek _ _,peek _ _⟩,?_⟩
  · change pair ten (next 10 x) (a+1+gain x-1) < 18
    rwa [show a+1+gain x-1=a+gain x by omega]
  · change pair ten (next 10 x) (width ten (next 10 x)-(a+L+1)-1) < 18
    rw [show width ten (next 10 x)-(a+L+1)-1=width ten (next 10 x)-1-(a+L+1) by omega]
    rwa [reflect (by omega)]
  · intro i lo hi
    have v := Marker.Run.start ten r
    have j : a+1+upper ten x 0 ≤ i := lo
    have f := v.ends i j (by omega)
    have := peek (next 10 x) i
    omega

theorem run_time {v : Nat → Frame → Nat} (cert : Certificate v)
    (r : Marker.Run ten x a L) (l : 2 ≤ a) (h : a+L+4 ≤ width ten x)
    (t : Nat) (bound : 45*t+332 ≤ 61*L) :
    orbit 10 x (t+2) ≠ rev 10 (orbit 10 x (t+2)) := by
  have p : 0 < x := Middle.positive ten (by omega)
  have w : width ten (next 10 x) = width ten x+gain x := (Middle.grows ten x p).1
  have one : gain x ≤ 1 := Nat.le_trans (advance_bounds x a).1 (advance_bounds x a).2
  rw [show t+2=1+(t+1) by omega,Middle.shift]
  exact lifetime cert (zone_start r l h) t (by omega)

#print axioms DecimalTypical.zone_start
#print axioms DecimalTypical.run_time
end DecimalTypical
