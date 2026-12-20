import ExactCheck
import ExactTrack
import StripFinal

/-! Precise schedule of every record with twelve visits in 53 steps. -/
namespace FourPhase.Prefix.Exacts
open Orbit

theorem strict_schedule {n : Nat} (p : 0 < n) :
    (hit n + hits n 52 = 12 ↔ Winner n) ∧
    (hits n 53 = 12 ↔ Winner (next n)) := tight checked p

theorem events {n : Nat} (p : 0 < n) (u : 12 ≤ hit n + hits n 52) :
    hit n = 1 ∧ hits n 52 = 11 ∧ Strict n route := force checked p u

theorem positive_events {n : Nat} (p : 0 < n) (u : 12 ≤ hits n 53) :
    hit (next n) = 1 ∧ hits (next n) 52 = 11 ∧ Strict (next n) route := by
  rw [show 53=52+1 by decide,shift_hits n 52] at u
  exact events (by unfold next; omega) u

/-- Full classification with all finite checks discharged. -/
theorem classification {n : Nat} (p : 0 < n) :
    (hit n + hits n 52 = 12 ↔ Strip.Placed n) ∧
    (hits n 53 = 12 ↔ Strip.Placed (next n)) :=
  Strip.equality checked p

#print axioms FourPhase.Prefix.Exacts.classification
#print axioms FourPhase.Prefix.Exacts.strict_schedule
#print axioms FourPhase.Prefix.Exacts.events
#print axioms FourPhase.Prefix.Exacts.positive_events
end FourPhase.Prefix.Exacts
