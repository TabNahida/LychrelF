import IntersectionWidth
import SetRuns

/-!
An exact-width restriction with a two-run return. The run certificate
proves safety for all lengths, including zero repeated input tiles.
-/
namespace Intersection
open Coded
variable {b : Nat} {hb : 1 < b}

def WideCap (p : Plan b) (c : SetRuns.Cap b) (n k h : Nat) : Prop :=
  Leads p c.row ∧ Independent p.input n (n+k) h ∧
    p.input.core.length = k ∧ p.first.core.length = k

instance (p : Plan b) (c : SetRuns.Cap b) (n k h : Nat) :
    Decidable (WideCap p c n k h) := by
  unfold WideCap
  infer_instance

theorem WideCap.width {n k h d m lower g : Nat} {p : Plan b} {c : SetRuns.Cap b}
    {xs : List RunCertificate.Row}
    (ok : WideCap p c n k h)
    (cycle : RunCertificate.chain b g c.first c.first xs = true)
    (eq : 2*n+k+2*h*m = d) (le : lower ≤ m) :
    AtWidth hb d lower := by
  obtain ⟨check,indep,u,v⟩ := ok
  refine ⟨n+k/2,n+k-k/2,h,m,?_,?_,?_,le,?_,?_⟩
  · omega
  · omega
  · omega
  · exact Leads.restrict hb check (SetRuns.safe hb cycle) indep (k/2) (by omega)
  · exact Leads.diagonal hb check (SetRuns.safe hb cycle) indep (k/2) (by omega) (by omega)

#print axioms Intersection.WideCap.width
end Intersection
