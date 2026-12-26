import Intersection

/-!
A second way to close an intersection certificate. The last row can
lead into any two-run family certified by RunCertificate. The two runs
grow at the same rate and occupy the former positions of the tiles.
-/
namespace SetRuns
open Coded Intersection
variable {b : Nat}

structure Cap (b : Nat) where
  ends : Pair b
  core : Word b
  l : Fin b
  r : Fin b
  width : Nat
  outerDepth : Nat
  innerDepth : Nat

def Cap.row (c : Cap b) : Row b :=
  ⟨c.ends,fun _ => ⟨List.replicate c.width c.l,List.replicate c.width c.r⟩,c.core⟩

def Cap.first (c : Cap b) : RunCertificate.Row :=
  ⟨c.ends.r.length,c.outerDepth,c.core.length,c.innerDepth,value c.ends.l,c.l.val,
   value c.core,c.r.val,value c.ends.r⟩

theorem inside (c : Cap b) (w : Bits) :
    c.row.inside w =
      List.replicate (c.width*w.length) c.l ++ c.core ++ List.replicate (c.width*w.length) c.r := by
  induction w with
  | nil => simp [Row.inside,Cap.row]
  | cons i w ih =>
    rw [Row.inside,ih,List.length_cons,Nat.mul_succ]
    simp only [Cap.row,Pair.wrap,List.append_assoc]
    rw [← List.append_assoc, List.replicate_append_replicate,List.replicate_append_replicate,
        Nat.add_comm c.width]

theorem number (hb : 1 < b) (c : Cap b) (w : Bits) :
    c.row.num w = c.first.num b (c.width*w.length) := by
  have ev := RunCertificate.evaluate hb c.first c.ends.l c.core c.ends.r c.l c.r
    rfl rfl rfl rfl rfl rfl rfl (c.width*w.length)
  rw [RunCertificate.Row.num,ev,Nat.mul_comm,Nat.mul_div_cancel _ (by omega),Row.num,Row.word,inside]
  simp only [RunCertificate.word,Pair.wrap,List.append_assoc,Cap.row]

theorem safe (hb : 1 < b) {c : Cap b} {h : Nat} {xs : List RunCertificate.Row}
    (check : RunCertificate.chain b h c.first c.first xs = true) (w : Bits) :
    Lychrel hb (c.row.num w) := by
  rw [number hb]
  exact RunCertificate.checked hb check _

theorem trajectory (hb : 1 < b) {c : Cap b} {p : Plan b} {h : Nat}
    {xs : List RunCertificate.Row} (check : RunCertificate.chain b h c.first c.first xs = true)
    (ok : Leads p c.row) (w : Bits) :
    let n := p.input.num w
    iterate hb n (p.tail.length+2) = c.first.num b (c.width*w.length) ∧
    Lychrel hb (iterate hb n 2) ∧
    (Lychrel hb n ↔ (true,true) ∈ w) ∧ (VanLandingham.Lychrel b n ↔ (true,true) ∈ w) := by
  have later := safe hb check w
  exact ⟨(Leads.arrival hb ok w).trans (number hb c w),
     Leads.after_two hb ok w later,Leads.reduction hb ok w later⟩

#print axioms SetRuns.number
#print axioms SetRuns.safe
#print axioms SetRuns.trajectory
end SetRuns
