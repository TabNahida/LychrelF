import EarlyData

/-!
The window 0..18 has checkpoints after 12, 16 and 18 edges.
The window 18..26 treats the fastest sixth visit. A deviation on
an event costs a unit, in addition to the charge for each visit.
-/
namespace FourPhase.Early

def marks (i : Nat) := (64393007 >>> i)%2
def shifts (i : Nat) := (2183504 >>> i)%2
def wrong (i m d : Nat) :=
  (if m=marks i then 0 else 1) + (if d=shifts i then 0 else 1)

def raw (v : Triple) := table v.a v.b >>> (270*v.c)
def lane (p i : Nat) := (p >>> (10*i))%1024
def fund (v : Triple) := lane (raw v)

def checkpoint (p : Nat) : Bool :=
  decide (lane p 0 = 512 ∧ 512 ≤ lane p 12 ∧ 512 ≤ lane p 16 ∧
          lane p 18 = 512 ∧ lane p 26 = 512)

def valid (p q m d i : Nat) : Bool :=
  decide (40*m + wrong i m d + lane q (i+1) ≤ 40*marks i + lane p i)

def edge (v : Triple) (e : Nat) : Bool :=
  let w := v.move e
  (List.range 26).all (valid (raw v) (raw w) (v.mirror w) (v.inc e))

def scan (a : Nat) : Bool :=
  (List.range 19).all fun b => (List.range 19).all fun c =>
    let v : Triple := ⟨a,b,c⟩
    checkpoint (raw v) && (edge v 0 && edge v 1)

def Checks := ((List.range 18).map (·+1)).all scan = true

theorem local_checks (ok : Checks) {v : Triple} (good : v.Good) :
    checkpoint (raw v) = true ∧ edge v 0 = true ∧ edge v 1 = true := by
  obtain ⟨a,b,c⟩ := v
  change 1 ≤ a ∧ a < 19 ∧ b < 19 ∧ c < 19 at good
  have ax : a ∈ (List.range 18).map (·+1) :=
    List.mem_map.mpr ⟨a-1,List.mem_range.mpr (by omega),by omega⟩
  have s := List.all_eq_true.mp ok a ax
  have g := List.all_eq_true.mp s b (List.mem_range.mpr good.2.2.1)
  have t := List.all_eq_true.mp g c (List.mem_range.mpr good.2.2.2)
  exact ⟨(Bool.and_eq_true_iff.mp t).1,Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp t).2⟩

theorem fee (ok : Checks) {v : Triple} (good : v.Good)
    {e m i : Nat} (bit : e ≤ 1) (step : i < 26) (paid : m ≤ v.mirror (v.move e)) :
    40*m + wrong i m (v.inc e) + fund (v.move e) (i+1) ≤ 40*marks i + fund v i := by
  have t := (local_checks ok good).2
  have u : edge v e = true := by
    rcases (show e=0 ∨ e=1 by omega) with rfl|rfl
    · exact t.1
    · exact t.2
  have z := of_decide_eq_true (List.all_eq_true.mp u i (List.mem_range.mpr step))
  change 40*Triple.mirror v (v.move e) + wrong i (v.mirror (v.move e)) (v.inc e) +
      fund (v.move e) (i+1) ≤ 40*marks i + fund v i at z
  by_cases eq : m = v.mirror (v.move e)
  · rw [eq]; exact z
  unfold wrong at *
  split at z <;> split <;> omega

#print axioms FourPhase.Early.local_checks
#print axioms FourPhase.Early.fee
end FourPhase.Early
