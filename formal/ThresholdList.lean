import ThresholdPoly

/-! Connect an explicit list without repetitions to the existing tally of fixed-width decimal words. -/
namespace DecimalThreshold
open DecimalMoment
open PellMiddle (tally)
open Coded ImagePairs DecimalAncestor DecimalObstruction DecimalMiddle DecimalShare
set_option maxHeartbeats 4500000
set_option maxRecDepth 8192
variable {u v w : W} {q n k i j b x y z : Nat} {s t : Cut} {a : D}
variable {qs : List Nat} {ws : List W}

variable {P : W → Prop} {r L m d B S E : Nat}

open Classical

theorem all (L : Nat) (P : W → Prop) :
    tally L P=add (levels L) (unit P) := by
  induction L using Nat.strongRecOn generalizing P with
  | ind L ih =>
    match L with
    | 0 => simp [tally,levels,unit,DecimalMoment.add]
    | 1 =>
      have h : levels 1=(List.finRange 10).map (fun d => [d]) := by decide +kernel
      rw [h,add_map,tally]
      rfl
    | n+2 =>
      rw [levels,nest,tally]
      change add pairs (fun t => tally n (fun w => P (around w t))) = _
      rw [show (fun t => tally n (fun w => P (around w t)))=
          (fun t => add (levels n) (fun w => unit P (around w t))) from
        funext fun t => ih n (by omega) _]
      rw [swap]
      exact add_eq fun _ _ => (add_map _ _ _).symm

theorem explicit (nd : ws.Nodup) (ok : ∀ w, w∈ws ↔ w.length=L ∧ P w) :
    tally L P=ws.length := by
  rw [all,selected]
  have d : ((levels L).filter (fun w => decide (P w))).Nodup :=
    List.Pairwise.filter _ (once L)
  have same (w : W) : w∈(levels L).filter (fun w => decide (P w)) ↔ w∈ws := by
    rw [ok,List.mem_filter,decide_eq_true_eq,DecimalObstruction.listed]
  exact Nat.le_antisymm (d.length_le_of_subset fun {_} i => (same _).mp i)
    (nd.length_le_of_subset fun {_} i => (same _).mpr i)

theorem apart {rs : List Nat} (p : w∈flank qs [v]) (d : w∈flank rs [v])
    (l : qs.length=rs.length) : qs=rs := by
  induction qs generalizing rs w with
  | nil => exact (List.length_eq_zero_iff.mp l.symm).symm
  | cons q qs ih =>
    cases rs with
    | nil => simp at l
    | cons r rs =>
      obtain ⟨a,b,u,g,rfl,rfl⟩ := member.mp p
      obtain ⟨x,y,z,k,rfl,t⟩ := member.mp d
      obtain ⟨rfl,rfl,rfl⟩ := unwrap t
      rw [ih g k (by simpa using l)]

#print axioms explicit
#print axioms apart
end DecimalThreshold
