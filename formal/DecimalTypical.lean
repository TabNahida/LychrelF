import DecimalSchedules
import DecimalPrices

/-!
The decimal band estimate, without a potential hypothesis. The marker
count uses the separate weighted graph inequalities and the column check.
-/
namespace DecimalTypical
open Middle (width)
open Ordinary (orbit rev)

theorem guarded {x a L : Nat} (r : Marker.Run ten x a L)
    (l : 2 ≤ a) (h : a+L+4 ≤ width ten x)
    (t : Nat) (bound : 45*t+332 ≤ 61*L) :
    orbit 10 x (t+2) ≠ rev 10 (orbit 10 x (t+2)) :=
  run_time certificate r l h t bound

theorem guaranteed {x T a b : Nat} (start : Zone x a b) (fit : a+b+13 ≤ width ten x)
    (initial : x ≠ rev 10 x)
    (w : ∀ k, k ≤ 11 → path x k ∈ patterns → located (orbit 10 x k) T) :
    ∀ j, j ≤ T → orbit 10 x j ≠ rev 10 (orbit 10 x j) :=
  protected_range certificate start fit initial w

#print axioms DecimalTypical.guarded
#print axioms DecimalTypical.guaranteed
end DecimalTypical
