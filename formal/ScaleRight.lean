import ScaleData

/-! Check the right block for all exponents, splitting at 23. The slopes
are reproduced independently by scripts/scale_digits.py. -/
namespace ScaleDigits
set_option maxHeartbeats 32000000
set_option maxRecDepth 12000

def patches_oddEnd : List Patch := [
    ⟨1,[0,0,0,0,0,0,0,0,1,1,0,0,0,0,0,0,0,0]⟩,
    ⟨2,[0,0,0,0,0,0,0,0,4,8,4,0,0,0,0,0,0,0,0]⟩,
    ⟨4,[0,0,0,0,0,0,0,0,24,40,40,24,0,0,0,0,0,0,0,0]⟩,
    ⟨6,[0,0,0,0,0,0,0,8,128,248,256,248,
      128,8,0,0,0,0,0,0,0]⟩,
    ⟨8,[0,0,0,0,0,0,8,152,592,1456,1888,1888,
      1456,592,152,8,0,0,0,0,0,0]⟩,
    ⟨10,[0,0,0,0,0,8,176,1072,3440,8184,12768,14240,
      12768,8184,3440,1072,176,8,0,0,0,0,0]⟩,
    ⟨12,[0,0,0,0,8,200,600,7192,22920,49736,79512,101976,
      101976,79512,49736,22920,7192,600,200,8,0,0,0,0]⟩,
    ⟨14,[0,0,0,8,224,1224,5504,46496,148864,300576,512640,700272,
      762688,700272,512640,300576,148864,46496,5504,1224,224,8,0,0,
      0]⟩]

theorem oddEnd_large :
    complete (2^23) Block.oddEnd.part (Block.oddEnd.tape (2^23) (2^23)) 23 patches_oddEnd := by
  decide +kernel

theorem oddEnd_small (n : Nat) (lo : 5 ≤ n) (hi : n<23) : Block.oddEnd.test n := by
  have hs : n=5 ∨ n=6 ∨ n=7 ∨ n=8 ∨ n=9 ∨ n=10 ∨ n=11 ∨ n=12 ∨ n=13 ∨
      n=14 ∨ n=15 ∨ n=16 ∨ n=17 ∨ n=18 ∨ n=19 ∨ n=20 ∨ n=21 ∨ n=22 := by omega
  rcases hs with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide +kernel

theorem Block.oddEnd_ok {L : Nat} (hl : 5 ≤ L) : Block.oddEnd.works L :=
  certified hl oddEnd_small oddEnd_large

end ScaleDigits
