import AltBlocks

/-! The complete catalogue of ternary alternating outputs. -/
namespace Ribbon.Farey.Alt
open AltCount
set_option maxHeartbeats 8000000
set_option maxRecDepth 8192

def third : Row := ⟨1,2,3,0,1,[0,2,2,0,2,2,1,1],[0,2,2]⟩

theorem thirdLoop : third.loop := by
  exact ⟨rfl,rfl,fun w => by cases w <;> rfl,fun w => by cases w <;> rfl⟩

theorem thirdIn (k : Nat) : third.record k ∈ ascendingList (8*k+3) :=
  Row.inside thirdLoop rfl (by decide) k

def fifth : Row := ⟨1,2,1,0,3,[0,2,2,1,1,0,2,2],[0,2,2,1,1]⟩

theorem fifthLoop : fifth.loop := by
  exact ⟨rfl,rfl,fun w => by cases w <;> rfl,fun w => by cases w <;> rfl⟩

theorem fifthIn (k : Nat) : fifth.record k ∈ ascendingList (8*k+5) :=
  Row.inside fifthLoop rfl (by decide) k

def seventh : Row := ⟨0,1,2,3,0,[0,1,1,2,0,0,2,0],[0,1,1,2,0,0,2]⟩

theorem seventhLoop : seventh.loop := by
  exact ⟨rfl,rfl,fun w => by cases w <;> rfl,fun w => by cases w <;> rfl⟩

theorem seventhIn (k : Nat) : seventh.record k ∈ ascendingList (8*k+7) :=
  Row.inside seventhLoop rfl (by decide) k

def leftNine : Row := ⟨0,1,0,3,2,[0,0,1,1,2,0,0,2],[0,0,1,1,2,0,0,2,0]⟩

theorem leftNineLoop : leftNine.loop := by
  exact ⟨rfl,rfl,fun w => by cases w <;> rfl,fun w => by cases w <;> rfl⟩

theorem leftNineIn (k : Nat) : leftNine.record k ∈ ascendingList (8*k+9) :=
  Row.inside leftNineLoop rfl (by decide) k

def middleNine : Row := ⟨1,2,0,3,2,[2,2,1,1,0,2,2,0],[2,2,1,1,0,2,2,0,1]⟩

theorem middleNineLoop : middleNine.loop := by
  exact ⟨rfl,rfl,fun w => by cases w <;> rfl,fun w => by cases w <;> rfl⟩

theorem middleNineIn (k : Nat) : middleNine.record k ∈ ascendingList (8*k+9) :=
  Row.inside middleNineLoop rfl (by decide) k

def rightNine : Row := ⟨1,2,1,1,3,[1,1,0,2,2,0,2,2],[1,1,0,2,2,0,2,2,1]⟩

theorem rightNineLoop : rightNine.loop := by
  exact ⟨rfl,rfl,fun w => by cases w <;> rfl,fun w => by cases w <;> rfl⟩

theorem rightNineIn (k : Nat) : rightNine.record k ∈ ascendingList (8*k+9) :=
  Row.inside rightNineLoop rfl (by decide) k

theorem sameRecords {l m : List Record} (u : (l.map label).Nodup)
    (sub : ∀ a ∈ m,a ∈ l) (e : l.map label=m.map label) : l=m := by
  have eq : l.length=m.length := by simpa using congrArg List.length e
  apply List.ext_getElem eq
  intro i f g
  apply (unmap u).2 _ (List.getElem_mem f) _ (sub _ (List.getElem_mem g))
  have t := congrArg (fun w => w[i]?) e
  simpa [List.getElem?_map,List.getElem?_eq_getElem f,List.getElem?_eq_getElem g] using t

theorem singleRow (k : Nat) (v : Nat) (u : Row)
    (hv : 3≤v) (odd : v%2=1)
    (mem : u.record k ∈ ascendingList v) (size : (labels (v%8)).length=1) :
    ascendingList v=[u.record k] := by
  have l := congrArg List.length (quotient hv odd)
  rw [List.length_map,size] at l
  match e : ascendingList v with
  | [a] => rw [e] at mem;rw [List.mem_singleton.mp mem]
  | [] | _::_::_ => rw [e] at l;simp at l

theorem threeRows (k : Nat) :
    ascendingList (8*k+9)=[leftNine.record k,middleNine.record k,rightNine.record k] := by
  apply sameRecords (noRepeats (by omega) (by omega))
  · intro a e;simp at e
    rcases e with rfl|rfl|rfl
    · exact leftNineIn k
    · exact middleNineIn k
    exact rightNineIn k
  rw [quotient (by omega) (by omega),show (8*k+9)%8=1 by omega]
  cases k <;> rfl

def formula (v : Nat) : List Record :=
  if v%8=1 then [leftNine.record (v/8-1),middleNine.record (v/8-1),rightNine.record (v/8-1)]
  else if v%8=3 then [third.record (v/8)]
  else if v%8=5 then [fifth.record (v/8)]
  else [seventh.record (v/8)]

theorem explicitList {v : Nat} (hv : 3≤v) (odd : v%2=1) : ascendingList v=formula v := by
  unfold formula
  split
  · rename_i h
    have e := threeRows (v/8-1)
    rw [show 8*(v/8-1)+9=v by omega] at e
    exact e
  split
  · rename_i h
    refine singleRow (v/8) v third hv odd ?_ ?_
    · have e := thirdIn (v/8)
      rw [show 8*(v/8)+3=v by omega] at e;exact e
    rw [h];rfl
  split
  · rename_i h
    refine singleRow (v/8) v fifth hv odd ?_ ?_
    · have e := fifthIn (v/8)
      rw [show 8*(v/8)+5=v by omega] at e;exact e
    rw [h];rfl
  refine singleRow (v/8) v seventh hv odd ?_ ?_
  · have e := seventhIn (v/8)
    rw [show 8*(v/8)+7=v by omega] at e;exact e
  rw [show v%8=7 by omega];rfl

#print axioms explicitList
end Ribbon.Farey.Alt
