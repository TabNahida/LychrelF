import EndExamples
import RunCertificate

/-!
Check a finite long return using a claimed width for each addition.
The records below refer to actual canonical decimal digits.
-/
namespace EndFrames
open Coded RunCertificate

def march (x : Nat) : List Nat → Option Nat
  | [] => some x
  | n::ns =>
    if 0 < n ∧ n ≤ 2^10 ∧ 10^(n-1) ≤ x ∧ x < 10^n then
      march (x+fixedReverse 10 10 n x) ns
    else none

theorem sound {x y : Nat} {ns : List Nat} (e : march x ns = some y) :
    Ordinary.orbit 10 x ns.length = y := by
  rw [Ordinary.orbit_eq ten]
  induction ns generalizing x with
  | nil => simpa [march,iterate] using e
  | cons n ns ih =>
    rw [march] at e
    split at e
    · rename_i h
      obtain ⟨z,l,v⟩ := EndpointGrowth.fixed_width ten n x h.2.2.2
      have lead := leading ten z (by omega) (by rw [l,v]; exact h.2.2.1)
      have eq := (correct ten _ lead).2
      have rev := fixed_correct ten h.2.1 z l
      rw [v] at eq rev
      rw [List.length_cons,iterate,add,eq,← rev]
      exact ih e
    · contradiction

theorem common {x y a b u v w m n : Nat}
    (wa : 0 < w ∧ 10^(w-1) ≤ a ∧ a < 10^w ∧ b < 10^w)
    (inside : u < 10^m ∧ v < 10^n)
    (initial : (a*10^m+u)*10^w+b = x)
    (final : (a*10^n+v)*10^w+b = y) :
    Agree w x y := by
  obtain ⟨A,lA,vA⟩ := EndpointGrowth.fixed_width ten w a wa.2.2.1
  obtain ⟨B,lB,vB⟩ := EndpointGrowth.fixed_width ten w b wa.2.2.2
  obtain ⟨U,lU,vU⟩ := EndpointGrowth.fixed_width ten m u inside.1
  obtain ⟨V,lV,vV⟩ := EndpointGrowth.fixed_width ten n v inside.2
  have lead := leading ten A (by rw [lA]; exact wa.1) (by rw [lA,vA]; exact wa.2.1)
  have i := (correct ten _ (lead_append _ B (lead_append _ U lead))).2
  have j := (correct ten _ (lead_append _ B (lead_append _ V lead))).2
  rw [value_append,value_append,lB,vB,lU,vU,vA,initial] at i
  rw [value_append,value_append,lB,vB,lV,vV,vA,final] at j
  exact ⟨A,B,U,V,by omega,by omega,by rw [i,List.reverse_reverse],by rw [j,List.reverse_reverse]⟩

end EndFrames
