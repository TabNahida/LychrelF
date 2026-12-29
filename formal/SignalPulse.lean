import DecimalCross

namespace DecimalSignal
open DecimalStrip (O W ten cut)
set_option maxHeartbeats 1400000
set_option maxRecDepth 131072
variable {i j x y n r b : Nat} {u v : Nat → Nat} {m : Int}

def single_force (i : Nat) : Int := if i=51 then 11 else 0

theorem pair_diff (i : Nat) (h : i<53) :
    forcing left right i= -single_force i ∧
    forcing left right (i+53)=single_force i := by
  have r : (List.range 53).all (fun j =>
       decide (forcing left right j= -single_force j ∧
          forcing left right (j+53)=single_force j))=true := by decide +kernel
  exact of_decide_eq_true (List.all_eq_true.mp r i (List.mem_range.mpr h))

/-- Two coefficient vectors of the polynomial identity. No variable is
evaluated at roots of unity in these two checks. -/
theorem constant_term :
    Flow 0 block (fun i => -A*single_force i) (22*B) 0 :=
  audit_ok (by decide +kernel)

theorem linear_term :
    Flow 0 block (fun i => B*single_force i) 0 (22*B) :=
  audit_ok (by decide +kernel)

theorem pulse_identity (z : Int) :
    Flow 0 block (fun i => -(A-B*z)*single_force i) (22*B) (z*(22*B)) := by
  have p := constant_term.addScaled linear_term 1 z
  rw [Int.one_mul,Int.mul_zero,Int.add_zero,Int.mul_zero 1,Int.zero_add] at p
  apply p.change
  intro i _
  grind

theorem pulse_weight : score block single_force = 22*C*B := by decide +kernel

theorem transfer (a b : Int) (p : Flow 0 block single_force a b) :
    B*b-A*a=22*B := by
  obtain ⟨u,e⟩ := p.transfer
  rw [block_D,block_H,pulse_weight] at e
  have g : C≠0 := by decide
  apply Int.eq_of_mul_eq_mul_left g
  grind

end DecimalSignal
