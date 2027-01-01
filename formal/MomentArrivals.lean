import MomentLinked

/-! For a fixed first sum, two fixed starting states suffice for the two possible predecessor widths. -/
namespace DecimalMoment
open Coded ImagePairs DecimalAncestor DecimalObstruction DecimalMiddle DecimalShare
set_option maxHeartbeats 4500000
set_option maxRecDepth 8192
variable {u v w : W} {q n k i j b x y z : Nat} {s t : Cut} {a : D}
variable {qs : List Nat} {ws : List W}

theorem flat_length (s : Cut) (h : legal qs) :
    (run qs s).length=paths flat qs (code s) := by
  induction qs generalizing s with
  | nil => rfl
  | cons q qs ih =>
    obtain ⟨e,g⟩ := split_valid h
    rw [paths,←flat_eq e,add_map,run]
    generalize edges q s=es
    induction es with
    | nil => rfl
    | cons t es step =>
      rw [List.flatMap_cons,List.length_append,step,ih t g]
      rfl

theorem shifted (a : Node) (v : W) (h : legal qs) :
    visits (flank qs [v]) a ≤ paths slide qs (index a) := by
  induction qs generalizing a with
  | nil =>
    rw [flank,starts,paths]
    unfold flag; split <;> decide
  | cons q qs ih =>
    obtain ⟨e,g⟩ := split_valid h
    rw [next_row,paths,←slide_eq e,add_map]
    exact add_le fun b _ => ih b g

def headFlat (q : Nat) : Cut := if q%2=0 then .a else .c
def headSlide (q : Nat) : Node := (⟨(q-1)%10,by omega⟩,.c)

theorem equal_width (q : Nat) (v : W) (h : legal (q::qs)) :
    ((family q qs v).filter (same q)).length ≤ paths flat qs (code (headFlat q)) := by
  have sub : (family q qs v).filter (same q) ⊆
      (flank (q::qs) [v]).filter (fun w => state w .a) := by
    intro w i
    obtain ⟨l,s⟩ := List.mem_filter.mp i
    exact List.mem_filter.mpr ⟨(List.mem_filter.mp l).1,((Bool.and_eq_true _ _).mp s).2⟩
  have d := List.Nodup.length_le_of_subset (List.Pairwise.filter (same q) (family_distinct q qs v)) sub
  rw [fixed] at d
  refine Nat.le_trans (Nat.le_trans d (List.length_filter_le _ _)) (Nat.le_of_eq ?_)
  rw [flat_length .a h,paths]
  change add (flat 0 q) _ = _
  simp only [flat,headFlat]
  split <;> simp [code,Cut.hi,Cut.lo,add]

theorem less_width (q : Nat) (v : W) (h : legal qs) :
    (short q qs v).length ≤ paths slide qs (index (headSlide q)) := by
  by_cases size : 1≤q ∧ q≤10
  · let b := (headSlide q).1
    have e : q=1+b.val := by
      simp only [b,headSlide,Nat.mod_eq_of_lt (show q-1<10 by omega)]
      omega
    have eq : (short q qs v).length=visits (flank qs [v]) (headSlide q) :=
      (congrArg (fun p => (short p qs v).length) e).trans (short_at b qs v)
    rw [eq]
    exact shifted _ v h
  have k := short_bound q qs v
  rw [ite_eq_right size] at k
  exact Nat.le_trans k (Nat.zero_le _)

def estimate (q : Nat) (qs : List Nat) :=
  paths flat qs (code (headFlat q)) + paths slide qs (index (headSlide q))

theorem estimate_bound (v : W) (h : legal (q::qs)) :
    (nonroots q qs v).length≤estimate q qs :=
  Nat.le_trans (addition (family q qs v) (same q) smaller)
    (Nat.add_le_add (equal_width q v h) (less_width q v (split_valid h).2))

#print axioms estimate_bound
end DecimalMoment
