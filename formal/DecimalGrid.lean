import StripCover
import StripOrbit

/-! The observations determine an entire orbit from its second step.
There is no need to assume anything about the presence of palindromes. -/
namespace DecimalStrip
set_option maxHeartbeats 1500000
set_option maxRecDepth 262144
variable {x y m n : Nat}

theorem from_second (e : O x 2 = O y 2) (t : Nat) (ht : 2≤t) :
    O x t=O y t := by
  induction t with
  | zero => omega
  | succ t ih =>
    by_cases a : t+1=2
    · rw [a,e]
    change Middle.next 10 (O x t)=Middle.next 10 (O y t)
    rw [ih (by omega)]

theorem forever (hx : 0<x) (hy : 0<y) (h : Grid x y n m)
    (cnt : n=9 ∨ n=6 ∧ W (Middle.next 10 x)=W x+1) :
    (∀ t, 2≤t → O x t=O y t) ∧ (∀ l, Grid x y l m) := by
  have future := from_second (second hx hy h cnt)
  refine ⟨future,?_⟩
  obtain ⟨e,f,g,b⟩ := h
  intro l
  refine ⟨e,f,g,?_⟩
  intro i hi
  unfold readings
  apply List.map_congr_left
  intro t _
  by_cases a : t<2
  · exact entry (b i hi) (by omega : t<n)
  · rw [future t (by omega)]

/-- A growth step can hide an ambiguity even if every subsequent
observation is supplied. Both second iterates are 1111001111. -/
theorem hidden :
    O 901000001 1≠O 909000101 1 ∧
    O 901000001 2=1111001111 ∧ O 909000101 2=1111001111 ∧
    ∀ n, Grid 901000001 909000101 n 3 := by
  refine ⟨by decide +kernel,by decide +kernel,by decide +kernel,?_⟩
  have h : Grid 901000001 909000101 6 3 := by
    refine ⟨by decide +kernel,by decide +kernel,by decide +kernel,?_⟩
    intro i hi
    rcases show i=0 ∨ i=1 ∨ i=2 by omega with rfl|rfl|rfl <;> decide +kernel
  exact (forever (by decide) (by decide) h (.inr ⟨rfl,by decide +kernel⟩)).2

theorem grid_five :
    Grid 99290001 99390001 5 2 ∧ W (Middle.next 10 99290001)=W 99290001+1 ∧
    O 99290001 2≠O 99390001 2 := by
  refine ⟨⟨by decide +kernel,by decide +kernel,by decide +kernel,?_⟩,
    by decide +kernel,by decide +kernel⟩
  intro i hi
  rcases show i=0 ∨ i=1 by omega with rfl|rfl <;> decide +kernel

theorem grid_eight :
    Grid 15030000 15130000 8 2 ∧ O 15030000 2≠O 15130000 2 := by
  refine ⟨⟨by decide +kernel,by decide +kernel,by decide +kernel,?_⟩,by decide +kernel⟩
  intro i hi
  rcases show i=0 ∨ i=1 by omega with rfl|rfl <;> decide +kernel

#print axioms DecimalStrip.forever
#print axioms DecimalStrip.grid_eight
#print axioms DecimalStrip.grid_five
#print axioms DecimalStrip.hidden
end DecimalStrip
