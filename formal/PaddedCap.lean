import WidthRuns

/-!
A fixed extra run in the middle changes the input length without
changing the list of variable tiles or the return certificate.
-/

namespace SetRuns
open Coded Intersection
variable {b : Nat} {hb : 1 < b} {p : Plan b} {c : Cap b}
    {s n k h g : Nat} {xs : List RunCertificate.Row}

def Cap.pad (c : Cap b) (s : Nat) : Cap b :=
  { c with core := List.replicate s c.l ++ c.core ++ List.replicate s c.r }

theorem pad_number (hb : 1 < b) (c : Cap b) (s : Nat) (w : Bits) :
    (c.pad s).row.num w = c.first.num b (s+c.width*w.length) := by
  have ev := RunCertificate.evaluate hb c.first c.ends.l c.core c.ends.r c.l c.r
    rfl rfl rfl rfl rfl rfl rfl (s+c.width*w.length)
  rw [RunCertificate.Row.num,ev,Nat.mul_comm,Nat.mul_div_cancel _ (by omega),
      Row.num,Row.word,inside]
  simp only [Cap.pad,RunCertificate.word,Pair.wrap,Cap.row,List.append_assoc]
  rw [← List.append_assoc (List.replicate _ _), List.replicate_append_replicate,
      ← List.append_assoc (List.replicate s c.r), List.replicate_append_replicate, Nat.add_comm (c.width*w.length)]

theorem pad_safe (hb : 1 < b) (cycle : RunCertificate.chain b g c.first c.first xs = true)
    (s : Nat) (w : Bits) : Lychrel hb ((c.pad s).row.num w) := by
  rw [pad_number hb]
  exact RunCertificate.checked hb cycle _

theorem pad_width {d m lower : Nat} (ok : WideCap p (c.pad s) n k h)
    (cycle : RunCertificate.chain b g c.first c.first xs = true)
    (eq : 2*n+k+2*h*m = d) (le : lower ≤ m) :
    AtWidth hb d lower := by
  obtain ⟨check,indep,u,v⟩ := ok
  refine ⟨n+k/2,n+k-k/2,h,m,?_,?_,?_,le,?_,?_⟩
  · omega
  · omega
  · omega
  · exact Leads.restrict hb check (pad_safe hb cycle s) indep (k/2) (by omega)
  · exact Leads.diagonal hb check (pad_safe hb cycle s) indep (k/2) (by omega) (by omega)

theorem pad_trajectory (hb : 1 < b) (ok : WideCap p (c.pad s) n k h)
    (cycle : RunCertificate.chain b g c.first c.first xs = true) (w : Bits) :
    let a := p.input.num w
    iterate hb a (p.tail.length+2) = c.first.num b (s+c.width*w.length) ∧
    Lychrel hb (iterate hb a 2) ∧
    (Lychrel hb a ↔ (true,true) ∈ w) ∧
    (VanLandingham.Lychrel b a ↔ (true,true) ∈ w) := by
  have later := pad_safe hb cycle s w
  exact ⟨(Leads.arrival hb ok.1 w).trans (pad_number hb c s w),
     Leads.after_two hb ok.1 w later, Leads.reduction hb ok.1 w later⟩

#print axioms SetRuns.pad_number
#print axioms SetRuns.pad_safe
#print axioms SetRuns.pad_width
#print axioms SetRuns.pad_trajectory
end SetRuns
