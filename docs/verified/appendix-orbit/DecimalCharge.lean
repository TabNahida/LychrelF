import DecimalPrice

/-! A certificate for all 12,996 edges of the three-pair graph. Outside
    the eight successive states listed below there is a positive charge. -/
namespace FourPhase.Triple

def face : Triple → Nat
  | ⟨8,12,9⟩ => 0
  | ⟨17,5,0⟩ => 1
  | ⟨8,13,5⟩ => 2
  | ⟨17,6,11⟩ => 3
  | ⟨8,14,8⟩ => 4
  | ⟨17,8,17⟩ => 5
  | ⟨8,16,16⟩ => 6
  | ⟨17,13,14⟩ => 7
  | _ => 8

def toll (v w : Triple) : Nat :=
  if v.face < 8 ∧ w.face = (v.face+1)%8 then 0 else 1

def test (v : Triple) (e : Nat) : Bool :=
  let w := v.move e
  decide (v.price ≤ 110 ∧ toll v w + 70*v.inc e + w.price ≤ 35+v.price)

def scan (a : Nat) : Bool :=
  (List.range 19).all fun b => (List.range 19).all fun c =>
    [0,1].all (test ⟨a,b,c⟩)

set_option maxRecDepth 16000
set_option maxHeartbeats 64000000
theorem checked : ((List.range 18).map (·+1)).all scan = true := by decide +kernel

theorem charge {v : Triple} (ok : v.Good) {e : Nat} (h : e ≤ 1) :
    v.price ≤ 110 ∧ toll v (v.move e) + 70*v.inc e + (v.move e).price ≤ 35+v.price := by
  obtain ⟨a,b,c⟩ := v
  change 1 ≤ a ∧ a < 19 ∧ b < 19 ∧ c < 19 at ok
  have ax : a ∈ (List.range 18).map (·+1) :=
    List.mem_map.mpr ⟨a-1,List.mem_range.mpr (by omega),by omega⟩
  have s := List.all_eq_true.mp checked a ax
  have g := List.all_eq_true.mp s b (List.mem_range.mpr ok.2.2.1)
  have t := List.all_eq_true.mp g c (List.mem_range.mpr ok.2.2.2)
  exact of_decide_eq_true (List.all_eq_true.mp t e (bit h))

theorem on_face {v w : Triple} (h : toll v w = 0) : v.face < 8 ∧ w.face = (v.face+1)%8 := by
  unfold toll at h
  split at h
  · assumption
  · contradiction

#print axioms FourPhase.Triple.checked
#print axioms FourPhase.Triple.charge
end FourPhase.Triple
