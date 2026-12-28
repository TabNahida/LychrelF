import DecimalAlternationHistory

/-!
The finite list of records is exact at every length 1..9. The witnesses
are supplied by the split census in scripts/decimal_alternation.cpp.
-/
namespace DecimalAlternation
open DecimalPhase
open Guard.Budget (ten)
open Middle (upper)
open Ordinary (orbit rev)
set_option maxHeartbeats 0
set_option maxRecDepth 32768

def starts (p g : Nat) : List Nat :=
  match p, g with
  | 1, 0 => [150, 1]
  | 1, 1 => [5, 29]
  | 2, 0 => [59, 5, 29]
  | 2, 1 => [155, 154, 3]
  | 3, 0 => [166, 155, 154, 16, 3]
  | 3, 1 => [69, 59, 7]
  | 4, 0 => [79, 69, 59, 8, 7]
  | 4, 1 => [166, 10526, 156, 17, 16, 4]
  | 5, 0 => [167, 166, 10526, 157, 156, 17, 117, 16, 4, 106]
  | 5, 1 => [79, 700095409, 729, 709, 8]
  | 6, 0 => [89, 79, 700095409, 729, 769, 859, 709, 8]
  | 6, 1 => [167, 100399607, 1697, 157, 105947, 17, 10000497207, 117, 107, 4]
  | 7, 0 => [167, 197, 100399607, 1697, 10717, 1197, 157, 105947, 1027, 17, 10000497207, 117, 137, 1017, 107, 4]
  | 7, 1 => [89, 889, 819, 859, 809]
  | 8, 0 => [89, 8059, 889, 8004309, 819, 80229, 859, 8009, 80209, 809]
  | 8, 1 => [167, 197, 1697, 1197, 157, 1003137]
  | 9, 0 => [167, 1397, 197, 1102197, 1697, 1402997, 1197, 1597, 1075997, 157]
  | 9, 1 => [89, 8059, 889, 819, 80229]
  | _, _ => []

def initialBit (p g : Nat) := if p%2 = 1 then g else 1-g

def run (p g x : Nat) : Prop :=
  last x p = g ∧ ∃ i, i < 2 ∧ follows i x p

def sample (p g x : Nat) : Bool :=
  let i := initialBit p g
  decide (0 < x ∧ last x p = g ∧ i < 2) &&
    each p (fun t => decide (upper ten (orbit 10 x t) 0 = rise (advance i t)))

def covered (p g : Nat) : Bool :=
  (starts p g).all (sample p g) &&
    decide ((starts p g).map (fun x => record x p) = records p g)

theorem samples : (each 9 fun k => each 2 (covered (k+1))) = true := by
  decide +kernel

theorem classification {p g m : Nat} (pos : 0 < p) (bound : p ≤ 9) (bit : g < 2) :
    (∃ x, run p g x ∧ record x p = m) ↔ m ∈ records p g := by
  constructor
  · rintro ⟨x,⟨e,i,t,f⟩,rfl⟩
    have a := allLengths t f pos
    rwa [Nat.min_eq_left bound,e] at a
  have w := atLt (atLt samples (i:=p-1) (by omega)) bit
  rw [show p-1+1 = p by omega] at w
  simp only [covered,Bool.and_eq_true,decide_eq_true_eq] at w
  rw [←w.2]
  intro h
  obtain ⟨x,mem,eq⟩ := List.mem_map.mp h
  have y := List.all_eq_true.mp w.1 x mem
  simp only [sample,Bool.and_eq_true,decide_eq_true_eq] at y
  have b := y.1.2.2
  refine ⟨x,⟨y.1.2.1,initialBit p g,b,by omega,y.1.1,?_⟩,eq⟩
  intro u lt
  have h := atLt y.2 lt
  exact of_decide_eq_true h

#print axioms classification
#print axioms allLengths
#print axioms onlyTail
end DecimalAlternation
