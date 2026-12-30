import SeamDisplay

namespace DecimalSeam
open DecimalStrip (Gate Cell ten W O cut factor)
open Middle (next)
set_option maxHeartbeats 1800000
set_option maxRecDepth 32768
variable {x y j k i n m p t u v d r : Nat}

open Bytes (depth original complete full_record long test_long value)
open Bytes.Run (correct)
open DecimalSignal (block legal projection_test)

theorem recorded_endpoints {s : Nat} {u v : Int}
    (w : s+53≤153) (h : compatible s=true)
    (l : legal block (leftSide s) (rightSide s) u v) :
    sumAt original.origin depth s=u ∧ sumAt original.origin depth (s+53)=v := by
  have a := projection_test.mp (column (correct complete.1).1 full_record w h)
  have b := projection_test.mp l
  exact ⟨a.1.trans b.1.symm,a.2.1.trans b.2.1.symm⟩

/-- The two adjacent windows in the 110,299-digit experiment are real,
and meet at the sum zero. See no_reset and no_loop for the two failed edits. -/
theorem original_join :
    0<original.origin ∧ W original.origin=110299 ∧
    sumAt original.origin depth 47=8 ∧ sumAt original.origin depth 100=0 ∧
    sumAt original.origin depth 153=3 := by
  have s := correct complete.1
  have u := recorded_endpoints (by decide) (by decide +kernel) glued.1
  have v := recorded_endpoints (by decide) (by decide +kernel) glued.2
  exact ⟨s.1,s.2.1,u.1,u.2,v.2⟩

/-- Three different requirements: specified gate, all outer sums, and
all exterior digits at each instant. They have the same extremal length. -/
theorem exact (p n : Nat) :
    ((∃ x j, 0<x ∧ copies x j p n) ↔ n≤bound p) ∧
    ((∃ x, 0<x ∧ follows x p n) ↔ n≤bound p) ∧
    ((∃ x, 0<x ∧ followsDigits x p n) ↔ n≤bound p) :=
  ⟨sharp p n,optimal_profiles p n⟩

theorem physical :
    0<long.origin ∧ W long.origin=110319 ∧ followsDigits long.origin 48 135 ∧
    ¬follows long.origin 48 136 := by
  have p := correct test_long.1
  refine ⟨p.1,p.2.1,fun t h => Bytes.long_ends (by omega),?_⟩
  intro a
  have h := (optimal_profiles 48 136).1.mp ⟨_,p.1,a⟩
  exact (by decide : ¬136≤bound 48) h

/-- A common true initial row, fixed outside conditions, an independent
bit at every round and a warning at every time. No complete trajectory
has the indicated repeating exterior. -/
theorem gap :
    0<value ∧ W value=110298 ∧
    (∀ f : Nat → Bool, Pinned value depth 6 (Bytes.join f) ∧ displays (Bytes.join f) ∧
      ∀ i, (Bytes.join f).G (53*i+43) (depth+6)=gate 1 ↔ f i=true) ∧
    (∀ S, displays S → DecimalExtension.From value S → False) ∧
    follows value 0 31 ∧ ¬follows value 0 32 := by
  refine ⟨Bytes.concrete.1,Bytes.concrete.2.1,
    fun f => ⟨Bytes.build f (Nat.le_refl _),exhibition f,Bytes.encode f⟩,?_,real_break⟩
  exact fun _ m h => no_seventh h.edge_ok (fun t j _ => h.checks t j) m

end DecimalSeam
