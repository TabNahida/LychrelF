import ShareEdges

/-! A literal shorter-width column count as a sum over at most
two continuations. The untouched word in the middle is arbitrary. -/
namespace DecimalShare
open Coded ImagePairs DecimalAncestor DecimalObstruction DecimalMiddle
set_option maxHeartbeats 3400000
set_option maxRecDepth 7000
variable {u v w : W} {q n k : Nat} {s t : Cut} {a b : D}
variable {qs : List Nat} {ws : List W}

variable {i j p r : Node}

def visits (ms : List W) (i : Node) :=
  ones (ms.map fun w => w++[i.1]) i.2

theorem visible (ms : List W) (i : Node) :
    visits ms i=(ms.filter fun w => state (w++[i.1]) i.2).length := by
  induction ms with
  | nil => rfl
  | cons w ms ih =>
    have e : visits (w::ms) i =
        flag (state (w++[i.1]) i.2)+visits ms i := rfl
    cases h : state (w++[i.1]) i.2 <;> simp [e,h,ih,flag,Nat.add_comm]

theorem total_visits (ms : List W) (ps : List (D × D)) (i : Node) :
    visits (ps.flatMap fun p => ms.map fun w => around w p) i=
      ((ps.flatMap fun p => (route p.1.val i.1.val i.2).map fun s => (p.2,s)).map
        (visits ms)).sum := by
  have add (u v : List W) : visits (u++v) i=visits u i+visits v i := by
    simp [visible]
  induction ps with
  | nil => rfl
  | cons p ps ih =>
    rw [List.flatMap_cons,List.flatMap_cons,List.map_append,List.sum_append,add,ih]
    have h := mass i.2 (ms.map (·++[p.2])) (p.1,i.1)
    simp only [List.map_map,Function.comp_def,around,wrap] at h
    rw [List.map_map]
    congr 1
    unfold visits
    rw [List.map_map]
    exact h

theorem next_row (q : Nat) (qs : List Nat) (v : W) (i : Node) :
    visits (flank (q::qs) [v]) i =
      ((choices i q).map (visits (flank qs [v]))).sum :=
  total_visits _ _ i

theorem starts (v : W) (i : Node) :
    visits [v] i=flag (state (v++[i.1]) i.2) := by
  simp [visits,ones,sumAt,DecimalObstruction.bit]

theorem one_or_two (i : Node) (q : Nat) :
    (choices i q=[] ∨ ∃ j, choices i q=[j]) ∨
    ∃ j p, choices i q=[j,p] ∧ link j p ∧ (q≠0 ∧ q≠18) ∧
      ((q=1 ∨ q=17) → residue i=high i+(if q=1 then 0 else 8)) := by
  have l := at_most_two i q
  have d := clean i q
  have g (j : Node) (h : j∈choices i q) := (possible i j q).mp h
  generalize choices i q=cs at l d g ⊢
  match cs with
  | [] => exact .inl (.inl rfl)
  | [j] => exact .inl (.inr ⟨j,rfl⟩)
  | j::p::cs =>
    have len : cs.length=0 := by simp only [List.length_cons] at l;omega
    obtain rfl := List.length_eq_zero_iff.mp len
    have ne : j≠p := by simpa using d
    have a := g j (by simp)
    have b := g p (by simp)
    exact .inr ⟨j,p,rfl,⟨mod_eq a b rfl,different_high a b ne⟩,
      ⟨fun h => ne (singleton a b (.inl h)),fun h => ne (singleton a b (.inr h))⟩,
      double_row a b ne⟩

#print axioms next_row
end DecimalShare
