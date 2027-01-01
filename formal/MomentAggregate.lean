import MomentStable

/-! Sum the cubic inequalities first at fixed outer sum and centre, then over all choices. -/
namespace DecimalMoment
open Coded ImagePairs DecimalAncestor DecimalObstruction DecimalMiddle DecimalShare
set_option maxHeartbeats 4500000
set_option maxRecDepth 8192
variable {u v w : W} {q n k i j b x y z : Nat} {s t : Cut} {a : D}
variable {qs : List Nat} {ws : List W}

open PellMiddle (tally)
variable {P : W → Prop} {r : Nat}

theorem fixed (h : stable P) (e : ∃ z, v=middle z)
    (a : q≤18) (g : qs∈profiles n) :
    linear (unitCost^n) (group P q qs v) (group (hit P) q qs v)
      (4*(bill qs * estimate q qs^3)) := by
  have low := hit_le P q qs v
  apply tangent _ low
  by_cases z : group P q qs v=0
  · rw [z,show group (hit P) q qs v=0 by omega];simp
  obtain ⟨d,l⟩ := listed g
  have b := half h e z
  have k : legal (q::qs) := by
    intro i p
    rcases List.mem_cons.mp p with rfl|t
    · exact a
    exact d i t
  have cap := hit_cap P v k
  rw [←l,←paid d]
  refine Nat.le_trans (Nat.mul_le_mul (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left b 2))
    (Nat.pow_le_pow_left cap 3)) (Nat.le_of_eq ?_)
  simp only [Nat.mul_pow,show 2^2=4 by decide];ac_rfl

theorem fixed_head (h : stable P) (e : ∃ z, v=middle z) (a : q≤18) (n : Nat) :
    linear (unitCost^n)
      (add (profiles n) (fun qs => group P q qs v))
      (add (profiles n) (fun qs => group (hit P) q qs v))
      (charge^n * 1616) := by
  refine increase (total _ _ _ _ _ (fun qs g => fixed h e a g)) ?_
  rw [left]
  have := joint q n
  omega

theorem full_head (h : stable P) (a : q≤18) (n r : Nat) :
    linear (unitCost^n)
      (add (centers r) (fun v => add (profiles n) (fun qs => group P q qs v)))
      (add (centers r) (fun v => add (profiles n) (fun qs => group (hit P) q qs v)))
      (charge^n * 16160) := by
  refine increase (total _ _ _ _ _ (fun v g => fixed_head h (short_centers g) a n)) ?_
  rw [add_const]
  have c : (centers r).length≤10 := by unfold centers;split <;> simp
  refine Nat.le_trans (Nat.mul_le_mul_right _ c) ?_
  omega

theorem scale_all (h : stable P) (pos : ∀ w, P w → 0<lead w) (n : Nat) (o : r≤1) :
    linear (unitCost^n) (tally (2*n+2+r) P) (tally (2*n+2+r) (hit P))
      (charge^n * 307040) := by
  rw [←grouped_positive n r o P pos,←grouped_positive n r o (hit P) (fun w i => pos w i.1)]
  refine increase (total _ _ _ _ _ (fun q g => full_head h (Nat.le_of_lt_succ
    (List.mem_range.mp g)) n r)) ?_
  rw [add_const,alphabet,List.length_range]
  omega

#print axioms scale_all
end DecimalMoment
