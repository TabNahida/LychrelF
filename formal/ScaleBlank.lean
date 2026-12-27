import ScaleData

/-! Check the empty block for all exponents, splitting at 23. The slopes
are reproduced independently by scripts/scale_digits.py. -/
namespace ScaleDigits
set_option maxHeartbeats 32000000
set_option maxRecDepth 12000

def patches_blank : List Patch := [
    ⟨1,[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]⟩,
    ⟨2,[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]⟩,
    ⟨4,[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]⟩,
    ⟨6,[0,0,0,0,0,0,0,0,0,0,0,0,
      0,0,0,0,0,0,0,0,0]⟩,
    ⟨8,[0,0,0,0,0,0,0,0,0,0,0,0,
      0,0,0,0,0,0,0,0,0,0]⟩,
    ⟨10,[0,0,0,0,0,0,0,0,0,0,0,0,
      0,0,0,0,0,0,0,0,0,0,0]⟩,
    ⟨12,[0,0,0,0,0,0,0,0,0,0,0,0,
      0,0,0,0,0,0,0,0,0,0,0,0]⟩,
    ⟨14,[0,0,0,0,0,0,0,0,0,0,0,0,
      0,0,0,0,0,0,0,0,0,0,0,0,
      0]⟩]

theorem blank_large :
    complete (2^23) Block.blank.part (Block.blank.tape (2^23) (2^23)) 23 patches_blank := by
  decide +kernel

theorem blank_small (n : Nat) (lo : 5 ≤ n) (hi : n<23) : Block.blank.test n := by
  have hs : n=5 ∨ n=6 ∨ n=7 ∨ n=8 ∨ n=9 ∨ n=10 ∨ n=11 ∨ n=12 ∨ n=13 ∨
      n=14 ∨ n=15 ∨ n=16 ∨ n=17 ∨ n=18 ∨ n=19 ∨ n=20 ∨ n=21 ∨ n=22 := by omega
  rcases hs with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide +kernel

theorem Block.blank_ok {L : Nat} (hl : 5 ≤ L) : Block.blank.works L :=
  certified hl blank_small blank_large

end ScaleDigits
