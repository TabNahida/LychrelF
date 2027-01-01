import ShareLimits

/-! The equally long case has no branching except at sum nine.
Count the available splits separately, with a positive first digit. -/
namespace DecimalShare
open Coded ImagePairs DecimalAncestor DecimalObstruction DecimalMiddle
set_option maxHeartbeats 3400000
set_option maxRecDepth 7000
variable {u v w : W} {q n k : Nat} {s t : Cut} {a b : D}
variable {qs : List Nat} {ws : List W}

def firstPairs (q : Nat) := (tiles q).filter fun p => 0<p.1.val
def firstClass (q : Nat) := if q=1 ∨ q=18 then 1 else if q=2 ∨ q=17 then 2 else 3

def test (q : Nat) : Bool :=
  let k := if options q=3 then 2 else 1
  (tiles q).length == min (q+1) (19-q) &&
  min 3 (tiles q).length == options q &&
  (firstPairs q).length == min q (19-q) &&
  (q==0 || min 3 (firstPairs q).length == firstClass q) &&
  decide ((edges q .a).length≤1) &&
  decide ((edges q .b).length≤k) &&
  decide ((edges q .c).length≤k) &&
  decide ((edges q .d).length≤k)

set_option maxHeartbeats 72000000 in
theorem tested (q : Nat) (small : q≤18) : test q=true := by
  have h : (List.range 19).all test=true := by decide +kernel
  exact List.all_eq_true.mp h q (List.mem_range.mpr (by omega))

theorem local_edges (q : Nat) (h : q≤18) :
    (tiles q).length=min (q+1) (19-q) ∧ min 3 (tiles q).length=options q ∧
    (firstPairs q).length=min q (19-q) ∧ (q=0 ∨ min 3 (firstPairs q).length=firstClass q) ∧
    (edges q .a).length≤1 ∧
    ∀ s, (edges q s).length ≤ if options q=3 then 2 else 1 := by
  have a := tested q h
  simp only [test,Bool.and_eq_true,beq_iff_eq,Bool.or_eq_true,decide_eq_true_eq,
    and_assoc] at a
  obtain ⟨w,x,y,z,i,j,l,r⟩ := a
  refine ⟨w,x,y,z,i,?_⟩
  intro s
  cases s
  · split <;> omega
  · exact j
  · exact l
  · exact r

def legal (qs : List Nat) := ∀ q∈qs, q≤18

theorem split_valid (g : legal (q::qs)) : q≤18 ∧ legal qs :=
  ⟨g _ (by simp),fun a h => g _ (by simp [h])⟩

theorem count_run (cs : List Cut) (d : Nat) (h : ∀ s, (run qs s).length≤d) :
    (cs.flatMap (run qs)).length≤cs.length*d := by
  induction cs with
  | nil => simp
  | cons i cs ih =>
    rw [List.flatMap_cons,List.length_append,List.length_cons,Nat.succ_mul]
    have := h i
    omega

theorem run_bound (g : legal qs) (s : Cut) : (run qs s).length≤2^large qs := by
  induction qs generalizing s with
  | nil => simp [run,large]
  | cons q qs ih =>
    obtain ⟨small,ok⟩ := split_valid g
    have cnt := (local_edges q small).2.2.2.2.2 s
    rw [run]
    refine Nat.le_trans (count_run _ _ (ih ok)) ?_
    have := Nat.mul_le_mul_right (2^large qs) cnt
    by_cases b : options q=3
    · have m : large (q::qs)=large qs+1 := by simp [large,b]
      rw [m,Nat.pow_succ,Nat.mul_comm _ 2]
      simpa [b] using this
    · have m : large (q::qs)=large qs := by simp [large,b]
      rw [m]
      simpa [b] using this

theorem flat_bound (g : legal (q::qs)) (v : W) :
    ((flank (q::qs) [v]).filter fun w => state w .a).length ≤ 2^large qs := by
  obtain ⟨small,ok⟩ := split_valid g
  have cnt := (local_edges q small).2.2.2.2.1
  rw [fixed]
  refine Nat.le_trans (List.length_filter_le _ _) ?_
  rw [run]
  have k := count_run (edges q .a) _ (run_bound ok)
  exact Nat.le_trans k (by simpa using Nat.mul_le_mul_right (2^large qs) cnt)

#print axioms flat_bound
end DecimalShare
