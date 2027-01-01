import MiddleFibre

/-! The low digit of the previous pair and the two boundary
carries determine a residue modulo eleven for a shorter parent. -/
namespace DecimalShare
open Coded ImagePairs DecimalAncestor DecimalObstruction DecimalMiddle
set_option maxHeartbeats 3400000
set_option maxRecDepth 7000
variable {u v w : W} {q n k : Nat} {s t : Cut} {a b : D}
variable {qs : List Nat} {ws : List W}

abbrev Node := D × Cut
variable {i j p r : Node}

def high (i : Node) := i.2.hi
def residue (i : Node) := (i.1.val+high i+11-i.2.lo)%11

def step (q : Nat) (i j : Node) :=
  ∃ (x : D) (d : Nat), x.val+j.1.val=q ∧ Column i.2 j.2 d x.val i.1.val

def link (i j : Node) := residue i=residue j ∧ high i≠high j

theorem mod11 (e : step q i j) : (residue i+residue j)%11=q%11 := by
  obtain ⟨x,d,h,z⟩ := e
  have := i.2.bits
  have := j.2.bits
  unfold Column at z
  unfold residue high
  omega

theorem mod_eq (e : step q i j) (f : step q r p) (h : residue i=residue r) :
    residue j=residue p := by
  have a := mod11 e
  have b := mod11 f
  rw [h] at a
  have u : residue j<11 := Nat.mod_lt _ (by decide)
  have v : residue p<11 := Nat.mod_lt _ (by decide)
  omega

theorem different_high (e : step q i j) (f : step q i p) (ne : j≠p) :
    high j≠high p := by
  obtain ⟨x,d,h,z⟩ := e
  obtain ⟨y,d',h',z'⟩ := f
  have := j.2.bits
  have := p.2.bits
  unfold Column at z z'
  unfold high
  intro eq
  have a : j.1=p.1 := Fin.ext (by omega)
  have b : j.2.lo=p.2.lo := by omega
  have c : j.2=p.2 := by
    generalize j.2=l at eq b ⊢
    generalize p.2=m at eq b ⊢
    cases l <;> cases m <;> simp_all [Cut.hi,Cut.lo]
  exact ne (Prod.ext a c)

theorem singleton (e : step q i j) (f : step q i p) (size : q=0 ∨ q=18) :
    j=p := by
  apply Classical.byContradiction
  intro ne
  have u := different_high e f ne
  obtain ⟨x,d,h,z⟩ := e
  obtain ⟨y,d',h',z'⟩ := f
  have := j.2.bits
  have := p.2.bits
  unfold Column at z z'
  unfold high at u
  omega

theorem preserve (e : step q i j) (f : step q r p) (h : link i r) (size : q=0 ∨ q=18) :
    link j p := by
  refine ⟨mod_eq e f h.1,?_⟩
  obtain ⟨x,d,a,z⟩ := e
  obtain ⟨y,d',b,z'⟩ := f
  have := i.2.bits
  have := r.2.bits
  have := j.2.bits
  have := p.2.bits
  unfold Column at z z'
  unfold link residue high at h
  unfold high
  omega

theorem double_row (e : step q i j) (f : step q i p) (ne : j≠p)
    (size : q=1 ∨ q=17) : residue i=high i+(if q=1 then 0 else 8) := by
  have u := different_high e f ne
  obtain ⟨x,d,h,z⟩ := e
  obtain ⟨y,d',h',z'⟩ := f
  have := i.2.bits
  have := j.2.bits
  have := p.2.bits
  unfold Column at z z'
  unfold high at u
  have equal : j.2.lo=p.2.lo := by omega
  have hi : i.1.val=i.2.lo+(if q=1 then 0 else 8) := by
    by_cases c : j.2.lo=i.2.hi
    · split <;> omega
    · split <;> omega
  unfold residue high
  split <;> omega

#print axioms mod11
end DecimalShare
