import MomentClasses

/-! Recover the fixed-width count from all the classes. The first digit is positive. -/
namespace DecimalMoment
open Coded ImagePairs DecimalAncestor DecimalObstruction DecimalMiddle DecimalShare
set_option maxHeartbeats 4500000
set_option maxRecDepth 8192
variable {u v w : W} {q n k i j b x y z : Nat} {s t : Cut} {a : D}
variable {qs : List Nat} {ws : List W}

open Classical
open PellMiddle (tally)

theorem grouped (n r : Nat) (s : r≤1) (P : W → Prop) :
    add (profiles n) (fun qs => add (centers r) (fun v =>
      add (flank qs [v]) (unit P)))=tally (2*n+r) P := by
  induction n generalizing P with
  | zero =>
    have e : r=0 ∨ r=1 := by omega
    rcases e with rfl|rfl <;> simp [tally,profiles,centers,flank,unit,add,Function.comp_def]
  | succ n ih =>
    rw [profiles,nest,show 2*(n+1)+r=2*n+r+2 by omega,tally]
    change _ = add pairs (fun t => tally (2*n+r) (fun w => P (around w t)))
    rw [← partition]
    apply add_eq
    intro q _
    rw [add_map]
    simp only [layer_count]
    have comm (qs : List Nat) :
        add (centers r) (fun v => add (tiles q) (fun t =>
          add (flank qs [v]) (unit (fun w => P (around w t)))))=
        add (tiles q) (fun t => add (centers r) (fun v =>
          add (flank qs [v]) (unit (fun w => P (around w t))))) :=
      swap _ _ _
    simp only [comm]
    rw [swap]
    exact add_eq fun t _ => ih _

theorem positive_group (q : Nat) (qs : List Nat) (v : W) (P : W → Prop)
    (pos : ∀ w, P w → 0<lead w) :
    group P q qs v=add (flank (q::qs) [v]) (unit P) := by
  rw [group,family,add_filter]
  apply add_eq
  intro w _
  by_cases p : P w
  · simp [pos w p]
  simp [unit,p]

theorem grouped_positive (n r : Nat) (s : r≤1) (P : W → Prop)
    (pos : ∀ w, P w → 0<lead w) :
    add alphabet (fun q => add (centers r) (fun v => add (profiles n) (fun qs =>
      group P q qs v))) = tally (2*n+2+r) P := by
  rw [show 2*n+2+r=2*(n+1)+r by omega,← grouped (n+1) r s,profiles,nest]
  apply add_eq
  intro q _
  rw [add_map,swap]
  simp only [positive_group _ _ _ P pos]

#print axioms grouped_positive
end DecimalMoment
