import StripReduce
import StripPart0
import StripPart1
import StripPart2

/-! The complete spatial classification, separated from the large
time certificate. In the final theorem that certificate is a parameter. -/
namespace FourPhase.Strip
open Orbit Prefix Prefix.Exacts

theorem complete : Complete := by
  intro m l
  rcases (show m=0 ∨ m=1 ∨ m=2 by omega) with rfl|rfl|rfl
  · exact complete0
  · exact complete1
  · exact complete2

theorem spatial {n : Nat} (p : 0 < n) : Winner n ↔ Placed n :=
  convert complete p

theorem equality {n d : Nat} {f : Nat → Tree} (certificate : Valid d f) (p : 0 < n) :
    (hit n + hits n 52 = 12 ↔ Placed n) ∧ (hits n 53 = 12 ↔ Placed (next n)) := by
  obtain ⟨a,b⟩ := tight certificate p
  exact ⟨a.trans (spatial p),b.trans (spatial (Early.later p))⟩

#print axioms FourPhase.Strip.complete
#print axioms FourPhase.Strip.spatial
#print axioms FourPhase.Strip.equality
end FourPhase.Strip
