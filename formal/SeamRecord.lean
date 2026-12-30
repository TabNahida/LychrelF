import SeamPhysical
import SeamExterior

namespace DecimalSeam.Bytes
open DecimalStrip (Gate Cell ten W O cut factor)
open Middle (next)
set_option maxHeartbeats 0
set_option maxRecDepth 32768
variable {x y j k i n m p t u v d r : Nat}

set_option exponentiation.threshold 1100000

/-- Construct the high word from both ends (least significant byte
at the corresponding end), and a middle read from left to right. -/
def assemble (h l m x : Nat) :=
  h%P depth+P depth*(x+P m*(mirror depth l%P depth))

/-- The thirteen middle digits are 8159285829608. -/
def original : Run :=
  ⟨110299,assemble heads tails 13 0x08000609020805080209050108,153,
    fun i => radix (DecimalSeam.left[i]?.getD 0)⟩

def required (i : Nat) :=
  original.seen i depth (DecimalSeam.left[i]?.getD 0) &&
  original.seen i (depth+1) (right[i]?.getD 0)

theorem complete : original.checked=true ∧ (List.range 153).all required=true := by
  decide +kernel

theorem full_record : traces original.origin depth sample 153 := by
  intro i h
  have p := List.all_eq_true.mp complete.2 i (List.mem_range.mpr h)
  simp only [required,Bool.and_eq_true] at p
  refine ⟨Run.identify complete.1 h (by decide) p.1,?_,?_⟩
  · intro z e
    simp only [sample,Option.some.injEq] at e
    exact e ▸ Run.identify complete.1 h (by decide) p.2
  simp [sample]

end DecimalSeam.Bytes
