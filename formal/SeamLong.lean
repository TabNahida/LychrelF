import SeamRecord
import SeamEnds

namespace DecimalSeam.Bytes
open DecimalStrip (Gate Cell ten W O cut factor)
open Middle (next)
set_option maxHeartbeats 0
set_option maxRecDepth 32768
variable {x y j k i n m p t u v d r : Nat}

set_option exponentiation.threshold 1100000

/-- Keep 55,143 digits at each end of phase 48. The middle in
left-to-right order is 911499901791998942070000005090006. -/
def long : Run :=
  ⟨110319,assemble (original.prefixBytes 48) (original.suffixBytes 48) 33
    0x060000000900050000000000000700020409080909010907010009090904010109,136,fun i => radix (aim i).left⟩

instance (t j : Nat) : Decidable (DecimalExtension.warning long.tape t j) := by
  unfold DecimalExtension.warning
  infer_instance

def marks (t : Nat) := decide
  (DecimalExtension.warning long.tape t 3 ∨ DecimalExtension.warning long.tape t 9)

def reads (t : Nat) :=
  long.seen t depth (aim t).left && marks t &&
  long.agrees t original ((48+t)%53) depth

theorem test_long : long.checked=true ∧ (List.range 136).all reads=true ∧
    original.agrees 53 original 0 depth=true ∧
    long.agrees 136 original 25 (depth-1)=true ∧
    lane (long.prefixBytes 136) (depth-1)≠lane (original.prefixBytes 25) (depth-1) := by
  decide +kernel

theorem read (h : t<136) :
    long.seen t depth (aim t).left=true ∧
    (DecimalExtension.warning long.tape t 3 ∨ DecimalExtension.warning long.tape t 9) ∧
    long.agrees t original ((48+t)%53) depth=true := by
  have e := List.all_eq_true.mp test_long.2.1 t (List.mem_range.mpr h)
  simpa only [reads,marks,Bool.and_eq_true,decide_eq_true_eq,and_assoc] using e

theorem long_record : traces long.origin depth aim 136 := by
  have c := Run.correct test_long.1
  intro i h
  obtain ⟨g,v,_⟩ := read h
  have d := c.2.2.data c.1 (show i<long.length from h)
  have a : depth<long.width := by decide
  refine ⟨Run.identify test_long.1 h a g,?_,?_⟩
  · simp [aim]
  intro _
  unfold DecimalExtension.warning at v
  rw [d.1,d.2 _ (Run.through h (by decide : 3<long.width) test_long.1),
    d.2 _ (Run.through h (by decide : 9<long.width) test_long.1)] at v
  exact v

theorem original_ends : Run.shared (O original.origin 53) (O original.origin 0) depth :=
  Run.ends complete.1 complete.1 (by decide : 53≤original.length)
    (by decide : 0≤original.length) (by decide) (by decide) test_long.2.2.1

theorem long_ends (h : t<136) :
    Run.shared (O long.origin t) (O original.origin ((48+t)%53)) depth :=
  Run.ends test_long.1 complete.1 (show t≤long.length from Nat.le_of_lt h)
    (show (48+t)%53≤original.length from
      Nat.le_trans (Nat.le_of_lt (Nat.mod_lt _ (by decide))) (by decide))
    (by decide) (by decide) (read h).2.2

theorem broken :
    Run.shared (O long.origin 136) (O original.origin 25) 55142 ∧
    ¬Run.shared (O long.origin 136) (O original.origin 25) 55143 := by
  have e := test_long.2.2.2
  refine ⟨Run.ends test_long.1 complete.1 (by decide) (by decide) (by decide)
    (by decide) e.1,?_⟩
  intro a
  have h := (a (depth-1) (by decide)).1
  rw [(Run.at_step test_long.1 (by decide : 136≤long.length)
      (by decide : depth-1<long.width)).1,
    (Run.at_step complete.1 (by decide : 25≤original.length)
      (by decide : depth-1<original.width)).1] at h
  exact e.2 h

end DecimalSeam.Bytes
