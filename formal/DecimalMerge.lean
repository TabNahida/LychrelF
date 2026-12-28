import DecimalTrackFrames

/-! The path starts partway through a twelve-step frame. The target is a
whole numeral, shared by a list of middle sums, at any number of repeats. -/
namespace DecimalMerge
open Coded EndPattern EndAgreement DecimalLifetime DecimalTracking

def meets (target a b : Word 10) (es : List (Action 10)) (m : Nat)
    (sample : Nat × List Nat) : Bool :=
  ends target es sample.2 (a.length+m+b.length) (combined a b m sample.1)

theorem merge {p q : Row 10} {es : List (Action 10)} {n m : Nat}
    {a b : Word 10} (target : Word 10) (cases : List (Nat × List Nat))
    (edge : exterior q 12 p (12-n) es = true)
    (shape : n ≤ 12 ∧ es.length = n ∧ a.length = b.length)
    (ok : cases.all (meets target a b es m) = true)
    (k : Nat) {x : Word 10} (width : x.length = m) (mem : total x ∈ cases.map Prod.fst) :
    let input := num p k (a ++ x ++ b)
    Ordinary.orbit 10 input n = num q k target ∧
      ∀ j, j ≤ n → Ordinary.orbit 10 input j ≠ Ordinary.rev 10 (Ordinary.orbit 10 input j) := by
  obtain ⟨⟨s,ys⟩,entry,eq⟩ := List.mem_map.mp mem
  change s = total x at eq
  have steps := List.all_eq_true.mp ok _ entry
  change ends target es ys (a.length+m+b.length) (combined a b m s) = true at steps
  have data : ends target es ys (a ++ x ++ b).length (total (a ++ x ++ b)) = true := by
    rw [combine a b x shape.2.2,List.length_append,List.length_append,width,←eq]
    exact steps
  obtain ⟨same,safe⟩ := follow edge data (by omega) k
  rw [shape.2.1] at same safe
  exact ⟨(Ordinary.orbit_eq ten _ n).trans same,fun j hj => by
    rw [Ordinary.orbit_eq ten]; exact safe j hj⟩

#print axioms merge
end DecimalMerge
