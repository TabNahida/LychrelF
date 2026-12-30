import SeamOptimal
import SeamPinned

namespace DecimalSeam
open DecimalStrip (Gate Cell ten W O cut factor)
open Middle (next)
set_option maxHeartbeats 1800000
set_option maxRecDepth 32768
set_option exponentiation.threshold 1100000
variable {x y j k i n m p t u v d r : Nat}

open DecimalExtension (Sheet actual real_edge real_cell cell edge warning Side)
open Bytes (depth original complete full_record long test_long)
open Bytes.Run (correct)
open Middle (pair)

/-- Require only the repeated outer sums, not the growth word or any
prescribed internal cuts. -/
def displays (S : Sheet) :=
  ∀ t j, j<depth → S.Q t j=pair ten (ref t) j

theorem at_real {S : Sheet} (h : 0<x) (c : edge S t)
    (q : ∀ i, i<j → cell S t i)
    (p : ∀ i, i<j → S.Q t i=pair ten x i)
    (r : ∀ i, i<j → S.Q (t+1) i=pair ten (next 10 x) i)
    (l : 0<j) (a : atCut x j d) : letter S t j d := by
  have e := restore c (real_edge h 0) q (fun i _ => real_cell h _ i) p r l
  exact ⟨e.1.trans a.1,(e.2 _ (Nat.le_refl _)).trans a.2⟩

theorem seam_of_display {S : Sheet} (c : ∀ t, edge S t)
    (q : ∀ t j, j<depth → cell S t j) (m : displays S) (t : Nat) :
    letter S t depth (code t) := by
  exact at_real (positive t) (c t) (q t) (m t)
    (fun i l => (m (t+1) i l).trans (shared_profile (successor t) i l).symm)
    (by decide) (opening t)

/-- Even dropping the initial condition and the marks cannot make
seven additional columns possible. -/
theorem no_seventh {S : Sheet} (c : ∀ t, edge S t)
    (q : ∀ t j, j<depth+7 → cell S t j) (m : displays S) : False :=
  obstruction S depth (seam_of_display c (fun t j h => q t j (by omega)) m)
    (fun t j _ h => q t j h)

theorem synchronized : (List.range 53).all (fun i =>
    Bytes.initial i%Bytes.P depth == original.row i%Bytes.P depth)=true := by
  decide +kernel

theorem exhibition (f : Nat → Bool) : displays (Bytes.join f) := by
  intro t j h
  have e := List.all_eq_true.mp synchronized (t%53) (List.mem_range.mpr (by omega))
  simp only [beq_iff_eq] at e
  rw [Bytes.outsideQ h,←Bytes.drop _ h,e,Bytes.drop _ h]
  have p := correct complete.1
  have u : t%53<original.length := by change t%53<153;omega
  show original.tape.Q (t%53) j=_
  exact p.2.2.identify p.1 (Nat.le_of_lt u) (Bytes.Run.through u
    (Nat.lt_of_lt_of_le h (by decide : depth≤original.width)) complete.1)

theorem sharp_display (k : Nat) : (∃ S, displays S ∧
    (∀ j, S.Q 0 j=pair ten Bytes.value j) ∧ (∀ t, edge S t) ∧
    (∀ t j, j<depth+k → cell S t j) ∧ (∀ t, warning S t 3 ∨ warning S t 9)) ↔ k≤6 := by
  constructor
  · rintro ⟨S,m,_,c,q,_⟩
    by_cases h : k≤6
    · exact h
    exact False.elim (no_seventh c (fun t j l => q t j (by omega)) m)
  intro h
  have a := Bytes.build (fun _ => false) h
  exact ⟨_,exhibition _,a.start,a.left,a.checks,a.flags⟩

theorem real_break : follows Bytes.value 0 31 ∧ ¬follows Bytes.value 0 32 := by
  have h := Bytes.concrete.1
  have q : profile Bytes.value (ref 0) depth := by
    intro j l
    exact (Bytes.start (fun _ => false) j).symm.trans (exhibition _ 0 j l)
  exact ⟨(profile_iff h).mpr ⟨q,Bytes.departure.1⟩,
    fun b => Bytes.departure.2.2 ((profile_iff h).mp b).2⟩

end DecimalSeam
