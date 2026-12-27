import ScaleData

/-! Check the two block for all exponents, splitting at 23. The slopes
are reproduced independently by scripts/scale_digits.py. -/
namespace ScaleDigits
set_option maxHeartbeats 32000000
set_option maxRecDepth 12000

def patches_two : List Patch := [
    ⟨1,[0,0,0,0,0,0,0,0,4,0,0,0,0,0,0,0,0]⟩,
    ⟨2,[0,0,0,0,0,0,0,4,12,12,4,0,0,0,0,0,0,0]⟩,
    ⟨4,[0,0,0,0,0,0,0,24,64,80,64,24,0,0,0,0,0,0,0]⟩,
    ⟨6,[0,0,0,0,0,0,8,152,344,520,520,344,152,8,0,0,0,0,0,0]⟩,
    ⟨8,[0,0,0,0,0,8,176,760,2080,3328,3680,3328,
      2080,760,176,8,0,0,0,0,0]⟩,
    ⟨10,[0,0,0,0,8,200,1312,4896,11768,20920,26432,26432,
      20920,11768,4896,1312,200,8,0,0,0,0]⟩,
    ⟨12,[0,0,0,8,224,912,10464,30592,72224,129392,179232,202480,
      179232,129392,72224,30592,10464,912,224,8,0,0,0]⟩,
    ⟨14,[0,0,8,248,1608,13880,60848,196304,452400,814672,1200576,1453760,
      1453760,1200576,814672,452400,196304,60848,13880,1608,248,8,0,0]⟩]

theorem two_large :
    complete (2^23) Block.two.part (Block.two.tape (2^23) (2^23)) 23 patches_two := by
  decide +kernel

theorem two_small (n : Nat) (lo : 5 ≤ n) (hi : n<23) : Block.two.test n := by
  have hs : n=5 ∨ n=6 ∨ n=7 ∨ n=8 ∨ n=9 ∨ n=10 ∨ n=11 ∨ n=12 ∨ n=13 ∨
      n=14 ∨ n=15 ∨ n=16 ∨ n=17 ∨ n=18 ∨ n=19 ∨ n=20 ∨ n=21 ∨ n=22 := by omega
  rcases hs with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide +kernel

theorem Block.two_ok {L : Nat} (hl : 5 ≤ L) : Block.two.works L :=
  certified hl two_small two_large

end ScaleDigits
