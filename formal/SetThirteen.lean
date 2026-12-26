import IntersectionCarry
import IntersectionDifference
import SetRuns

/-!
An intersection certificate in base thirteen. Transfer one bit between
tiles during the only step where their carries do not reset. The two
constant bands surrounding the final core both consist of eights.
-/
namespace SetThirteen
open Coded Intersection

abbrev hb : 1 < 13 := by decide

structure Data where
  plan : Plan 13
  fifth : Row 13
  sixth : CarryRow 13
  seventh : Row 13
  eighth : Row 13
  ninth : Row 13
  cap : SetRuns.Cap 13
  phases : List RunCertificate.Row

def before (s : Bool) : Coeff := if s then ⟨13,7,1,0⟩ else ⟨13,8,0,0⟩
def after (_ : Bool) : Coeff := ⟨1,0,1,1⟩
def normal : Coeff := ⟨1,0,0,0⟩
def grow : Coeff := ⟨13,3,1,0⟩

def Good (d : Data) (k : Nat) : Prop :=
  Leads d.plan d.fifth ∧ d.plan.tail.length = 3 ∧
  Bridge d.fifth d.seventh d.sixth before after ∧
  Edge normal d.seventh d.eighth ∧ Asym d.seventh ∧
  Edge grow d.eighth d.ninth ∧ Asym d.eighth ∧
  Edge normal d.ninth d.cap.row ∧ Asym d.ninth ∧
  RunCertificate.chain 13 3 d.cap.first d.cap.first d.phases = true ∧
  Independent d.plan.input 60 (60+k) 6 ∧ d.plan.input.core.length = k ∧
  d.plan.first.core.length = k ∧ d.cap.width = 6

instance (d : Data) (k : Nat) : Decidable (Good d k) := by
  unfold Good
  infer_instance

variable {d : Data} {k : Nat}

theorem midway (ok : Good d k) (w : Bits) :
    Lychrel hb (d.fifth.num w) ∧
    iterate hb (d.fifth.num w) 5 = d.cap.first.num 13 (6*w.length) := by
  obtain ⟨_,_,jump,e7,n7,e8,n8,e9,n9,cycle,_,_,_,width⟩ := ok
  have safe := SetRuns.safe hb cycle w
  have h9 := (both hb e9 w).2.mpr ⟨safe,mismatch e9 n9 w⟩
  have h8 := (both hb e8 w).2.mpr ⟨h9,mismatch e8 n8 w⟩
  have h7 := (both hb e7 w).2.mpr ⟨h8,mismatch e7 n7 w⟩
  obtain ⟨eq,start⟩ := Bridge.cross hb jump w h7
  refine ⟨start,?_⟩
  change iterate hb (iterate hb (d.fifth.num w) 2) 3 = _
  rw [eq,iterate,step hb e7,iterate,step hb e8,iterate,step hb e9,iterate,
      SetRuns.number hb,width]

theorem trajectory (ok : Good d k) (w : Bits) :
    let n := d.plan.input.num w
    iterate hb n 10 = d.cap.first.num 13 (6*w.length) ∧
    Lychrel hb (iterate hb n 2) ∧
    (Lychrel hb n ↔ (true,true) ∈ w) ∧ (VanLandingham.Lychrel 13 n ↔ (true,true) ∈ w) := by
  obtain ⟨safe,tail⟩ := midway ok w
  have arrival := Leads.arrival hb ok.1 w
  rw [ok.2.1] at arrival
  refine ⟨?_,Leads.after_two hb ok.1 w safe, Leads.reduction hb ok.1 w safe⟩
  change iterate hb (iterate hb (d.plan.input.num w) 5) 5 = _
  rw [arrival,tail]

theorem cuts (ok : Good d k) :
    Restriction hb (60+k/2) (60+k-k/2) 6 ∧
    Diagonal hb (60+k/2) (60+k-k/2) 6 := by
  have ready := ok.1
  have safe := fun w => (midway ok w).1
  obtain ⟨_,_,_,_,_,_,_,_,_,_,indep,e,f,_⟩ := ok
  exact ⟨Leads.restrict hb ready safe indep (k/2) (by omega),
         Leads.diagonal hb ready safe indep (k/2) (by omega) (by omega)⟩

#print axioms SetThirteen.midway
#print axioms SetThirteen.trajectory
#print axioms SetThirteen.cuts
end SetThirteen
