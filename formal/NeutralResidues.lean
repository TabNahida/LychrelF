import NeutralStart
import NeutralEven
import NeutralOdd
import NeutralOutside
import Neutral26A
import Neutral26B

/-! Necessary congruences for the normalized four-step cut problem.
A cut on 0101 is normalized by starting after L and complementing
the center when its last bit is one. -/
namespace NeutralFour

private theorem third {b : Int} (hb : 17 ≤ b) (h : feasible b 1 1 0) :
    b % 8 = 3 := by
  have x := h.1
  have y := h.2
  apply Classical.byContradiction
  intro bad
  have cases : b%4=0 ∨ b%4=2 ∨ b%8=1 ∨ b%8=5 ∨ b%16=7 ∨ b%16=15 := by omega
  rcases cases with r|r|r|r|r|r
  · apply noI3_2_0 ((b-20)/4) (by omega)
    rwa [show 20+4*((b-20)/4) = b by omega]
  · apply noI3_2_2 ((b-18)/4) (by omega)
    rwa [show 18+4*((b-18)/4) = b by omega]
  · apply noO3_3_1 ((b-17)/8) (by omega)
    rwa [show 17+8*((b-17)/8) = b by omega]
  · apply noO3_3_5 ((b-21)/8) (by omega)
    rwa [show 21+8*((b-21)/8) = b by omega]
  · apply noI3_4_7 ((b-23)/16) (by omega)
    rwa [show 23+16*((b-23)/16) = b by omega]
  · apply noI3_4_15 ((b-31)/16) (by omega)
    rwa [show 31+16*((b-31)/16) = b by omega]

private theorem fifth {b : Int} (hb : 17 ≤ b) (h : feasible b 1 0 1) :
    b % 4 = 2 := by
  have x := h.1
  apply Classical.byContradiction
  intro bad
  have cases : b%4=1 ∨ b%4=3 ∨ b%8=0 ∨ b%8=4 := by omega
  rcases cases with r|r|r|r
  · apply noI5_2_1 ((b-17)/4) (by omega)
    rwa [show 17+4*((b-17)/4) = b by omega]
  · apply noI5_2_3 ((b-19)/4) (by omega)
    rwa [show 19+4*((b-19)/4) = b by omega]
  · apply noI5_3_0 ((b-24)/8) (by omega)
    rwa [show 24+8*((b-24)/8) = b by omega]
  · apply noI5_3_4 ((b-20)/8) (by omega)
    rwa [show 20+8*((b-20)/8) = b by omega]

theorem residues {b a c d : Int} (hb : 17 ≤ b)
    (ha : a = 0 ∨ a = 1) (hc : c = 0 ∨ c = 1) (hd : d = 0 ∨ d = 1)
    (h : feasible b a c d) :
    a = 1 ∧ ((c = 1 ∧ d = 0 ∧ b % 8 = 3) ∨ (c = 0 ∧ d = 1 ∧ b % 4 = 2)) := by
  have x := h.1
  rcases ha with rfl|rfl <;> rcases hc with rfl|rfl <;> rcases hd with rfl|rfl
  · exfalso
    apply noI0_0_0 (b-17) (by omega)
    rwa [show 17+1*(b-17) = b by omega]
  · exfalso
    apply noI4_0_0 (b-17) (by omega)
    rwa [show 17+1*(b-17) = b by omega]
  · exfalso
    apply noI2_0_0 (b-17) (by omega)
    rwa [show 17+1*(b-17) = b by omega]
  · exfalso
    apply noI6_0_0 (b-17) (by omega)
    rwa [show 17+1*(b-17) = b by omega]
  · exfalso
    by_cases e : b%2=0
    · apply noI1_1_0 ((b-18)/2) (by omega)
      rwa [show 18+2*((b-18)/2) = b by omega]
    · apply noI1_1_1 ((b-17)/2) (by omega)
      rwa [show 17+2*((b-17)/2) = b by omega]
  · exact ⟨rfl, Or.inr ⟨rfl, rfl, fifth hb h⟩⟩
  · exact ⟨rfl, Or.inl ⟨rfl, rfl, third hb h⟩⟩
  · exfalso
    by_cases e : b%2=0
    · apply noI7_1_0 ((b-18)/2) (by omega)
      rwa [show 18+2*((b-18)/2) = b by omega]
    · apply noI7_1_1 ((b-17)/2) (by omega)
      rwa [show 17+2*((b-17)/2) = b by omega]

/-- Only the initial base 26 can survive in this progression. -/
theorem isolate26 {b a c d : Int} (hb : 17 ≤ b)
    (ha : a = 0 ∨ a = 1) (hc : c = 0 ∨ c = 1) (hd : d = 0 ∨ d = 1)
    (h : feasible b a c d) (r : b % 128 = 26) : b = 26 := by
  obtain ⟨rfl, old|⟨rfl, rfl, _⟩⟩ := residues hb ha hc hd h
  · omega
  have x := h.1
  apply Classical.byContradiction
  intro bad
  by_cases s : b%256=26
  · apply noI5_8_26 ((b-282)/256) (by omega)
    rwa [show 282+256*((b-282)/256) = b by omega]
  · apply noI5_8_154 ((b-154)/256) (by omega)
    rwa [show 154+256*((b-154)/256) = b by omega]

#print axioms residues
#print axioms isolate26
end NeutralFour
