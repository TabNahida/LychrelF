import DecimalFees
import DecimalOrbit

/-! A second charge on the same directed graph. The output digits can
    match in all three observed pairs only if this edge pays one unit.
    This is a necessary condition for an actual palindrome. -/
namespace FourPhase.Triple

def mirror (v w : Triple) : Nat :=
  let t := v.b + v.a/10
  if w.a = 2*(v.a%10) ∧ w.b = 2*(t%10) ∧ w.c = 2*((v.c+t/10)%10) then 1 else 0

def verifyFee (v : Triple) (e : Nat) : Bool :=
  let w := v.move e
  decide (v.fee ≤ 7 ∧ mirror v w + 4*v.inc e + w.fee ≤ 2+v.fee)

def feeScan (a : Nat) : Bool :=
  (List.range 19).all fun b => (List.range 19).all fun c =>
    [0,1].all (verifyFee ⟨a,b,c⟩)

set_option maxRecDepth 16000
set_option maxHeartbeats 64000000
theorem checked_hits : ((List.range 18).map (·+1)).all feeScan = true := by decide +kernel

theorem allowance {v : Triple} (ok : v.Good) {e : Nat} (h : e ≤ 1) :
    v.fee ≤ 7 ∧ mirror v (v.move e) + 4*v.inc e + (v.move e).fee ≤ 2+v.fee := by
  obtain ⟨a,b,c⟩ := v
  change 1 ≤ a ∧ a < 19 ∧ b < 19 ∧ c < 19 at ok
  have ax : a ∈ (List.range 18).map (·+1) :=
    List.mem_map.mpr ⟨a-1,List.mem_range.mpr (by omega),by omega⟩
  have s := List.all_eq_true.mp checked_hits a ax
  have g := List.all_eq_true.mp s b (List.mem_range.mpr ok.2.2.1)
  have t := List.all_eq_true.mp g c (List.mem_range.mpr ok.2.2.2)
  exact of_decide_eq_true (List.all_eq_true.mp t e (bit h))

#print axioms FourPhase.Triple.checked_hits
#print axioms FourPhase.Triple.allowance
end FourPhase.Triple
