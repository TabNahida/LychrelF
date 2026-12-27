import PalApart

/-! A growing binary sum that is a palindrome always comes from a
    palindrome two steps earlier on a (possibly different) trajectory. -/
namespace Spaced
open Middle Ordinary PalSteps PowerRoots ColumnTape
set_option maxHeartbeats 2900000
variable {x u i : Nat}

def Short (x : Nat) := 0<x ∧ W (next 2 x)=W x+1 ∧ rev 2 (next 2 x)=next 2 x

theorem Short.carry (h : Short x) : upper two x 0=1 := by
  have z := (grows two x h.1).1
  exact Nat.add_left_cancel (z.symm.trans h.2.1)

theorem Short.unit (h : Short x) : pair two x 0=1 ∧ lower two x 1=0 := by
  have k := (grows two x h.1).2 h.carry
  rw [equalEnds two h.2.2] at k
  have z := col two (size two h.1)
  have t : lower two x 0=0 := rfl
  unfold Col at z
  change pair two x 0=1 ∧ lower two x (0+1)=0
  omega

theorem Short.edges (h : Short x) (t : i<W x) :
    pair two x i=lower two x (i+1)+upper two x i ∧
    (0<i → lower two x (i+1)=upper two x (i-1)) := by
  induction i with
  | zero => exact ⟨by rw [h.unit.1,h.unit.2,h.carry],by omega⟩
  | succ i ih =>
    have u := (ih (by omega)).1
    have a := high_column two x i (by exact Nat.lt_of_succ_lt t)
    rw [h.carry,equalEnds two h.2.2] at a
    have lowBound : upper two x i≤1 := bit_bound two _ _
    have d := col two t
    unfold Col at d
    rw [Nat.add_sub_cancel]
    omega

theorem Short.twoOrMore (h : Short x) : 2≤W x := by
  have t : 0<W x := size two h.1
  have b := h.carry
  have c := h.unit.2
  by_cases e : W x=1
  · change lower two x (W x-0)=1 at b
    rw [e] at b
    exact False.elim (Nat.one_ne_zero (b.symm.trans c))
  omega

theorem Short.fold (h : Short x) (t : i<W x-1) :
    upper two x i = upper two x (W x-1-1-i) := by
  have v := (h.edges (show i+1<W x by omega)).2 (by omega)
  rw [Nat.add_sub_cancel] at v
  rw [←v]
  change lower two x (i+1+1)=lower two x (W x-(W x-1-1-i))
  rw [show W x-(W x-1-1-i)=i+1+1 by omega]

def Inside (x u : Nat) : Prop := P u ∧ W x=W u+1 ∧
  ∀ j, j<W x → pair two x j=pair two (2*u) j

theorem Short.inside (h : Short x) : ∃ u, Inside x u := by
  let d := W x-1
  let f := upper two x
  let w := num 2 d f
  have r := h.twoOrMore
  have t : 0<d := by unfold d;omega
  have a : Legal 2 d f := fun i _ => Nat.lt_succ_of_le (bit_bound two _ _)
  have c : 0<f (d-1) := by
    have q := h.fold (i:=0) t
    rw [Nat.sub_zero] at q
    exact Nat.lt_of_lt_of_eq (Nat.lt_of_lt_of_eq (by decide : 0<1) h.carry.symm) q
  obtain ⟨l,s⟩ := exactDigits two a c t
  change W w=d at l
  have e : 0<w := positive two (by change 0<W w;omega)
  have m : P w := by
    refine ⟨e,?_⟩
    unfold w
    rw [reverseNum two a c t]
    exact equal (fun i hi => (h.fold hi).symm)
  have eq (i : Nat) (b : i<W x) : L w i=upper two x i := by
    by_cases y : i<d
    · exact s i y
    have q : W x-i=1 := by unfold d at *;omega
    rw [show L w i=0 from blank two (show W w≤i by omega)]
    change 0=lower two x (W x-i)
    rw [q,h.unit.2]
  refine ⟨w,m,by unfold d at *;omega,?_⟩
  intro j b
  rw [columns m,eq j b,(h.edges b).1]
  cases j with
  | zero => rw [first0 e,h.unit.2]
  | succ j =>
    rw [shift e,eq j (by omega),(h.edges b).2 (by omega),Nat.add_sub_cancel]

theorem Inside.sum (h : Inside x u) : next 2 x=3*u := by
  have row (a : Nat) : num 2 (W a) (pair two a)=next 2 a := by
    unfold pair W
    rw [plus,represent two,opposite two];rfl
  have w : W x=W (2*u) := h.2.1.trans (Shift.widthTimes two h.1.1).symm
  rw [←step h.1,←row,←row (2*u)]
  exact (equal h.2.2).trans (by rw [w])

theorem shortIff (p : 0<x) : Short x ↔ ∃ u, Inside x u ∧ Thick u := by
  constructor
  · intro h
    obtain ⟨u,e⟩ := h.inside
    have s : P (3*u) := ⟨Nat.mul_pos (by decide) e.1.1,by rw [←e.sum];exact h.2.2⟩
    have g := (grows two (2*u) (twice e.1.1)).1
    change W (next 2 (2*u))=W (2*u)+upper two (2*u) 0 at g
    rw [step e.1,←e.sum,h.2.1,e.2.1,show W (2*u)=W u+1 from Shift.widthTimes two e.1.1] at g
    exact ⟨u,e,(inflated e.1 s (by omega)).thick⟩
  rintro ⟨u,e,t⟩
  have h := thickOK e.1 t
  refine ⟨p,?_,by rw [e.sum];exact h.2⟩
  have g := (grows two (2*u) (twice e.1.1)).1
  rw [step e.1,thickUpper e.1 t,first e.1,Shift.widthTimes two e.1.1] at g
  rw [e.sum,e.2.1]
  exact g

end Spaced
