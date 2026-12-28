import DecimalTrackFrames
import DecimalCeiling

/- The additive constant four in the depth estimate is necessary. -/
namespace DecimalCeiling
open Coded EndPattern DecimalLifetime DecimalTracking

def initial := 5233469886015940932929797469523202292418202292418202292418202292418202294813000033027042933027042933027042933027042933023258647079293390385107880633325
def last := 10466830773031771866859504938046405684825405684825405684825405684825405594816184955055185855055185855055185855055185855046518295058585780880214770276650
def before : Word 10 := word row3 4 [2,9,4,8,1,3,0,0,0,0,3]
def after : Word 10 := word row4 4 [5,5,9,4,8,1,6,1,8,4,9,5]
def sums (x : Word 10) := List.zipWith (fun a b => a.val + b.val) x x.reverse
def reference (p : Row 10) :=
  List.zipWith (fun a b => a.val + b.val) (high p 5) (low p 5).reverse

set_option maxRecDepth 8192
set_option maxHeartbeats 12000000

theorem sharp :
    Ordinary.orbit 10 initial 1 = last ∧
    Ordinary.width 10 initial = 151 ∧ Ordinary.width 10 last = 152 ∧
    (sums (digits ten initial)).take 71 = (reference row3).take 71 ∧
    (sums (digits ten initial)).take 72 ≠ (reference row3).take 72 ∧
    (sums (digits ten last)).take 76 = (reference row4).take 76 := by
  have a : value before = initial := by decide +kernel
  have b : value after = last := by decide +kernel
  have pre := (correct ten before (by decide +kernel)).2
  have post := (correct ten after (by decide +kernel)).2
  rw [a] at pre
  rw [b] at post
  rw [Ordinary.orbit, Ordinary.orbit, Ordinary.reversal ten, Ordinary.width_eq ten,
      Ordinary.width_eq ten, pre, post]
  decide +kernel

#print axioms sharp
end DecimalCeiling
