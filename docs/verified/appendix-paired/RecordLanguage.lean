import RecordAutomaton

/-!
Half a palindromic block placement, outer end first. A terminal
half-block straddles the (zero) centre. Otherwise the innermost
gap crosses the centre. The gap counts distances between starts.
-/
namespace RecordRank

def allowed (d : Nat) : Prop := d = 24 ∨ 26 ≤ d

inductive Half : Bool → List Bool → Prop
  | center : Half true [true,false]
  | last (odd : Bool) (r : Nat) (h : allowed (5+2*r+odd.toNat)) :
      Half odd (block ++ pad r)
  | add (r : Nat) (h : allowed (5+r)) {odd w} (tail : Half odd w) :
      Half odd (block ++ pad r ++ w)

def accepts (odd : Bool) (w : List Bool) : Prop := finish odd (seen w) = true

theorem after (r : Nat) : run 0 (pad r) = min 21 r := by
  induction r with
  | zero => rfl
  | succ r ih =>
    rw [show pad (r+1) = pad r ++ [false] by
          simp [pad,List.replicate_succ']]
    rw [append,ih,run,run]
    unfold step
    simp [show ¬21 < min 21 r by omega]
    omega

theorem final_gap (odd : Bool) (r : Nat) :
    accepts odd (block ++ pad r) ↔ allowed (5+2*r+odd.toNat) := by
  change finish odd (run 0 (pad r)) = true ↔ _
  rw [after]
  cases odd <;> simp [finish,allowed] <;> omega

theorem gap (odd : Bool) (r : Nat) (w : List Bool) :
    accepts odd (block ++ pad r ++ true::w) ↔
    allowed (5+r) ∧ accepts odd (true::w) := by
  rw [List.append_assoc]
  change finish odd (run 0 (pad r ++ true::w)) = true ↔ _
  rw [append,after,run]
  have eq : step (min 21 r) true =
      if min 21 r = 19 ∨ min 21 r = 21 then 22 else 26 := by
    simp [step,show ¬21 < min 21 r by omega]
  have cond : min 21 r = 19 ∨ min 21 r = 21 ↔ allowed (5+r) := by
    unfold allowed
    omega
  rw [eq]
  split
  · rename_i h
    rw [and_iff_right (cond.mp h)]
    rfl
  · rename_i h
    rw [dead]
    have nh := mt cond.mpr h
    cases odd <;> simp [finish,nh]

theorem forward {odd : Bool} {w : List Bool} (h : Half odd w) :
    (∃ v, w = true::v) ∧ accepts odd w := by
  induction h with
  | center => exact ⟨⟨[false],rfl⟩,rfl⟩
  | last odd r g => exact ⟨⟨[false,false,false,true] ++ pad r,rfl⟩,(final_gap ..).2 g⟩
  | add r g _ ih =>
    obtain ⟨⟨v,rfl⟩,h⟩ := ih
    exact ⟨⟨[false,false,false,true] ++ pad r ++ true::v,rfl⟩,(gap ..).2 ⟨g,h⟩⟩

theorem zeros (w : List Bool) :
    ∃ r, w = pad r ∨ ∃ t, w = pad r ++ true::t := by
  induction w with
  | nil => exact ⟨0,Or.inl rfl⟩
  | cons x w ih =>
    cases x
    · obtain ⟨r,h|⟨t,h⟩⟩ := ih
      · exact ⟨r+1,Or.inl (by rw [h,pad,pad,List.replicate_succ])⟩
      · exact ⟨r+1,Or.inr ⟨t,by rw [h,pad,pad,List.replicate_succ,List.cons_append]⟩⟩
    · exact ⟨0,Or.inr ⟨w,rfl⟩⟩

theorem reject (odd : Bool) (w : List Bool) : finish odd (run 26 w) ≠ true := by
  rw [dead]; cases odd <;> decide

theorem leading {odd : Bool} {w : List Bool} (h : accepts odd w) :
    (odd = true ∧ w = [true,false]) ∨ ∃ t, w = block ++ t := by
  unfold accepts at h
  cases w with
  | nil => exact False.elim (reject odd [] h)
  | cons x w =>
    cases x
    · exact False.elim (reject odd [] h)
    cases w with
    | nil => cases odd <;> contradiction
    | cons x w =>
      cases x
      case true => exact False.elim (reject odd w h)
      cases w with
      | nil =>
        cases odd
        · contradiction
        · exact Or.inl ⟨rfl,rfl⟩
      | cons x w =>
        cases x
        case true => exact False.elim (reject odd w h)
        cases w with
        | nil => cases odd <;> contradiction
        | cons x w =>
          cases x
          case true => exact False.elim (reject odd w h)
          cases w with
          | nil => cases odd <;> contradiction
          | cons x w =>
            cases x
            · exact False.elim (reject odd w h)
            · exact Or.inr ⟨w,rfl⟩

theorem placement (odd : Bool) (w : List Bool) :
    accepts odd w ↔ Half odd w := by
  refine ⟨?_,fun h => (forward h).2⟩
  intro h
  rcases leading h with ⟨rfl,rfl⟩|⟨v,rfl⟩
  · exact Half.center
  obtain ⟨r,rfl|⟨t,rfl⟩⟩ := zeros v
  · exact Half.last odd r ((final_gap ..).1 h)
  rw [← List.append_assoc] at h ⊢
  obtain ⟨d,e⟩ := (gap ..).1 h
  exact Half.add r d ((placement odd (true::t)).mp e)
termination_by w.length
decreasing_by
  subst_vars
  simp [pad,block]
  omega

#print axioms RecordRank.after
#print axioms RecordRank.final_gap
#print axioms RecordRank.gap
#print axioms RecordRank.placement
end RecordRank
