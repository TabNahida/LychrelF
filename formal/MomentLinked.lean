import MomentShift
import MomentAligned

/-! The three paths have the same residue. There are 88 tests, including mixed triples that are never needed. -/
namespace DecimalMoment
open Coded ImagePairs DecimalAncestor DecimalObstruction DecimalMiddle DecimalShare
set_option maxHeartbeats 4500000
set_option maxRecDepth 8192
variable {u v w : W} {q n k i j b x y z : Nat} {s t : Cut} {a : D}
variable {qs : List Nat} {ws : List W}

set_option maxHeartbeats 210000000

def validSlide (u : Triple) :=
  decide (u.1/2<11 ∧ u.2.1/2=u.1/2 ∧ u.2.2/2=u.1/2)

/-- Four weights per residue, indexed by the number of high carry bits. -/
def table : List Nat :=
  [84,45,25,15,37,40,46,67,23,24,27,34,18,18,19,23,
   17,16,16,18,18,16,16,17,23,19,18,18,34,27,24,23,
   67,46,40,37,15,25,45,84,31,1,1,31]

def weightSlide (u : Triple) :=
  table[4*(u.1/2)+u.1%2+u.2.1%2+u.2.2%2]?.getD 0

def twins (r : Nat) := [2*r,2*r+1]

theorem slide_test : verified slide validSlide weightSlide := by
  have t : (List.range 11).all (fun r =>
      (cart (twins r) (twins r) (twins r)).all (valid slide validSlide weightSlide))=true := by
    decide +kernel
  rintro ⟨i,j,k⟩ h
  have f : i/2<11 ∧ j/2=i/2 ∧ k/2=i/2 := of_decide_eq_true h
  have p := List.all_eq_true.mp t (i/2) (List.mem_range.mpr f.1)
  have a (x : Nat) (e : x/2=i/2) : x∈twins (i/2) := by simp [twins];omega
  exact List.all_eq_true.mp p _ (member_cart (a _ rfl) (a _ f.2.1) (a _ f.2.2))

theorem bound_slide (j : Node) (n : Nat) :
    add (profiles n) (fun qs => bill qs * paths slide qs (index j)^3) ≤ charge^n * 84 := by
  have b : (List.range 22).all (fun i => decide (weightSlide (i,i,i)≤84))=true := by
    decide +kernel
  have e := smallIndex j
  have s : validSlide (index j,index j,index j)=true :=
    decide_eq_true (show index j/2<11 ∧ index j/2=index j/2 ∧ index j/2=index j/2 by omega)
  exact Nat.le_trans (cubic slide_test n _ s) (Nat.mul_le_mul_left _
    (of_decide_eq_true (List.all_eq_true.mp b _ (List.mem_range.mpr e))))

#print axioms bound_slide
end DecimalMoment
