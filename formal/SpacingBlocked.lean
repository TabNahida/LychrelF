import SpacingColumns

namespace DecimalRead.Template.Spacing
open Guard.Budget (ten qBound)
open Middle (pair)
set_option maxHeartbeats 0
set_option maxRecDepth 8192
variable {x : Nat}

def short : List Four :=
  [⟨4,5,5,10⟩, ⟨8,10,11,0⟩, ⟨17,1,3,1⟩, ⟨8,9,4,4⟩, ⟨16,18,8,8⟩]

def long : List Four :=
  [⟨8,9,4,6⟩, ⟨16,18,8,13⟩, ⟨7,16,17,12⟩, ⟨15,13,16,6⟩, ⟨6,10,11,13⟩, ⟨13,1,4,8⟩]

theorem shallow : each 19 (fun e =>
    blocked ⟨⟨13,1,4,6⟩,e,0,0⟩ false short &&
    blocked ⟨⟨17,1,3,12⟩,e,0,0⟩ false long &&
    (e == 9 || blocked ⟨⟨17,1,3,3⟩,e,0,0⟩ false long)) = true := by decide +kernel

-- Prove each sixth sum separately so each reduction fits in the kernel.
def trial (f : Nat) := each 19 fun g => blocked ⟨⟨17,1,3,3⟩,9,f,g⟩ true long

theorem at0 : trial 0 = true := by decide +kernel
theorem at1 : trial 1 = true := by decide +kernel
theorem at2 : trial 2 = true := by decide +kernel
theorem at3 : trial 3 = true := by decide +kernel
theorem at4 : trial 4 = true := by decide +kernel
theorem at5 : trial 5 = true := by decide +kernel
theorem at6 : trial 6 = true := by decide +kernel
theorem at7 : trial 7 = true := by decide +kernel
theorem at8 : trial 8 = true := by decide +kernel
theorem at9 : trial 9 = true := by decide +kernel
theorem at10 : trial 10 = true := by decide +kernel
theorem at11 : trial 11 = true := by decide +kernel
theorem at12 : trial 12 = true := by decide +kernel
theorem at13 : trial 13 = true := by decide +kernel
theorem at14 : trial 14 = true := by decide +kernel
theorem at15 : trial 15 = true := by decide +kernel
theorem at16 : trial 16 = true := by decide +kernel
theorem at17 : trial 17 = true := by decide +kernel
theorem at18 : trial 18 = true := by decide +kernel

theorem deeper {f : Nat} (l : f<19) : trial f = true := by
  have e : f=0 ∨ f=1 ∨ f=2 ∨ f=3 ∨ f=4 ∨ f=5 ∨ f=6 ∨ f=7 ∨ f=8 ∨ f=9 ∨
      f=10 ∨ f=11 ∨ f=12 ∨ f=13 ∨ f=14 ∨ f=15 ∨ f=16 ∨ f=17 ∨ f=18 := by omega
  rcases e with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact at0
  · exact at1
  · exact at2
  · exact at3
  · exact at4
  · exact at5
  · exact at6
  · exact at7
  · exact at8
  · exact at9
  · exact at10
  · exact at11
  · exact at12
  · exact at13
  · exact at14
  · exact at15
  · exact at16
  · exact at17
  · exact at18

theorem short_block (hx : 0<x) (w : read x = ⟨13,1,4,6⟩) : ¬follows x short := by
  intro z
  have p := extract shallow (qBound x 4)
  simp only [Bool.and_eq_true] at p
  apply impossible (deep:=false) hx z
  simp only [cols,w,Bool.false_eq_true,↓reduceIte]
  exact p.1.1

theorem long_block (hx : 0<x) (w : read x = ⟨17,1,3,3⟩ ∨ read x = ⟨17,1,3,12⟩) :
    ¬follows x long := by
  intro z
  have p := extract shallow (qBound x 4)
  simp only [Bool.and_eq_true,Bool.or_eq_true,beq_iff_eq] at p
  rcases w with w|w
  · rcases p.2 with e|k
    · apply impossible (deep:=true) hx z
      simp only [cols,w,e,↓reduceIte]
      exact extract (deeper (qBound x 5)) (qBound x 6)
    apply impossible (deep:=false) hx z
    simp only [cols,w,Bool.false_eq_true,↓reduceIte]
    exact k
  apply impossible (deep:=false) hx z
  simp only [cols,w,Bool.false_eq_true,↓reduceIte]
  exact p.1.2

end DecimalRead.Template.Spacing
