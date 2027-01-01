import MomentCubes
import PellTally

/-! Regroup the original fixed-width tally by opposite sums and a centre of zero or one digit. -/
namespace DecimalMoment
open Coded ImagePairs DecimalAncestor DecimalObstruction DecimalMiddle DecimalShare
set_option maxHeartbeats 4500000
set_option maxRecDepth 8192
variable {u v w : W} {q n k i j b x y z : Nat} {s t : Cut} {a : D}
variable {qs : List Nat} {ws : List W}

open Classical
open PellMiddle (tally)
variable {P : W → Prop}

noncomputable def unit (P : W → Prop) (w : W) : Nat := if P w then 1 else 0
noncomputable def group (P : W → Prop) (q : Nat) (qs : List Nat) (v : W) :=
  add (family q qs v) (unit P)

def centers (r : Nat) : List W := if r=0 then [[]] else (List.finRange 10).map fun d => [d]

theorem short_centers {r : Nat} (p : w∈centers r) :
    ∃ z, w=middle z := by
  unfold centers at p
  split at p
  · exact ⟨none,List.mem_singleton.mp p⟩
  · obtain ⟨d,_,rfl⟩ := List.mem_map.mp p
    exact ⟨some d,rfl⟩

theorem add_filter {α : Type} (xs : List α) (p : α → Bool) (f : α → Nat) :
    add (xs.filter p) f = add xs (fun x => if p x then f x else 0) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    unfold add at *
    cases e : p x <;> simp [ih,e]

theorem single (q : Nat) (t : Nat) (h : q<19) :
    add alphabet (fun a => if q==a then t else 0)=t := by
  have k : ∀ n, q<n → add (List.range n) (fun a => if q==a then t else 0)=t := by
    intro n p
    rw [←add_filter (List.range n) (fun a => q==a) (fun _ => t)]
    have e : ((List.range n).filter (fun a => q==a))=[q] := by
      have s : ((List.range n).filter (fun a => q==a)).Nodup :=
        List.Pairwise.filter _ List.nodup_range
      have b (i : Nat) : i∈(List.range n).filter (fun a => q==a) ↔ i=q := by
        simp;omega
      generalize (List.range n).filter _ = l at s b ⊢
      cases l with
      | nil => exact (List.not_mem_nil ((b q).mpr rfl)).elim
      | cons x xs =>
        have h : x=q := (b x).mp (by simp)
        subst x
        have h0 : xs=[] := by
          apply Classical.byContradiction
          intro ne
          obtain ⟨z,hz⟩ := List.exists_mem_of_ne_nil xs ne
          have i := (b z).mp (.tail _ hz)
          exact (List.nodup_cons.mp s).1 (i ▸ hz)
        rw [h0]
    rw [e,add_const];simp
  exact k 19 h

theorem partition (f : D × D → Nat) :
    add alphabet (fun q => add (tiles q) f)=add pairs f := by
  simp only [tiles,add_filter]
  rw [swap]
  refine add_eq ?_
  rintro ⟨a,b⟩ _
  exact single (a.val+b.val) _ (by omega)

theorem layer_count (qs : List Nat) (v : W) (P : W → Prop) (q : Nat) :
    add (flank (q::qs) [v]) (unit P)=add (tiles q) (fun t =>
      add (flank qs [v]) (unit (fun w => P (around w t)))) := by
  rw [flank,nest]
  exact add_eq fun _ _ => add_map _ _ _

#print axioms partition
end DecimalMoment
