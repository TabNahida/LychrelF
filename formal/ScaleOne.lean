import ScaleData

/-! Check the one block for all exponents, splitting at 23. The slopes
are reproduced independently by scripts/scale_digits.py. -/
namespace ScaleDigits
set_option maxHeartbeats 32000000
set_option maxRecDepth 12000

def patches_one : List Patch := [
    ⟨1,[0,0,0,0,0,0,0,0,2,0,0,0,0,0,0,0,0]⟩,
    ⟨2,[0,0,0,0,0,0,0,2,6,6,2,0,0,0,0,0,0,0]⟩,
    ⟨4,[0,0,0,0,0,0,2,8,30,48,30,8,2,0,0,0,0,0,0]⟩,
    ⟨6,[0,0,0,0,0,2,14,44,164,288,288,164,44,14,2,0,0,0,0,0]⟩,
    ⟨8,[0,0,0,0,2,20,92,340,926,1688,2056,1688,
      926,340,92,20,2,0,0,0,0]⟩,
    ⟨10,[0,0,0,2,26,158,422,2242,6090,10238,13590,13590,
      10238,6090,2242,422,158,26,2,0,0,0]⟩,
    ⟨12,[0,0,2,32,242,976,4008,13216,35656,65840,91164,102016,
      91164,65840,35656,13216,4008,976,242,32,2,0,0]⟩,
    ⟨14,[0,2,38,344,1800,7694,24314,92400,220560,404772,608684,736544,
      736544,608684,404772,220560,92400,24314,7694,1800,344,38,2,0]⟩]

theorem one_large :
    complete (2^23) Block.one.part (Block.one.tape (2^23) (2^23)) 23 patches_one := by
  decide +kernel

theorem one_small (n : Nat) (lo : 5 ≤ n) (hi : n<23) : Block.one.test n := by
  have hs : n=5 ∨ n=6 ∨ n=7 ∨ n=8 ∨ n=9 ∨ n=10 ∨ n=11 ∨ n=12 ∨ n=13 ∨
      n=14 ∨ n=15 ∨ n=16 ∨ n=17 ∨ n=18 ∨ n=19 ∨ n=20 ∨ n=21 ∨ n=22 := by omega
  rcases hs with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide +kernel

theorem Block.one_ok {L : Nat} (hl : 5 ≤ L) : Block.one.works L :=
  certified hl one_small one_large

end ScaleDigits
