import DecimalBranching

/-!
Exactness of the cover for strings of nines. A leading sum of
seventeen gives a positive input and a positive intermediate word.
-/
namespace DecimalAncestor
open Coded ImagePairs
set_option maxHeartbeats 1000000

theorem distinct {vs : List W} (x y : D) (h : vs.Nodup) :
    (sides x y vs).Nodup :=
  List.Pairwise.map _ (fun _ _ ne e => ne (unwrap e).2.2) h

theorem disjoint {x y a b : D} {v w : List W}
    (h : x ≠ a) (hv : v.Nodup) (hw : w.Nodup) :
    (sides x y v ++ sides a b w).Nodup := by
  refine List.nodup_append.mpr ⟨distinct _ _ hv,distinct _ _ hw,?_⟩
  intro u i t j
  obtain ⟨_,_,rfl⟩ := List.mem_map.mp i
  obtain ⟨_,_,rfl⟩ := List.mem_map.mp j
  exact fun e => h (unwrap e).1

def Good (s : Cut) (z : Option D) (q : List Nat) (v : List W) : Prop :=
  v.Nodup ∧ ∀ w ∈ v, Profile z q w ∧ Arrives s w

theorem sideGood {s t : Cut} {x y : D} {r q : Nat} {qs : List Nat} {z : Option D}
    {v : List W} (h : Good t z qs v) (col : Column s t r x.val y.val)
    (e : x.val+y.val = q) : Good s z (q::qs) (sides x y v) := by
  refine ⟨distinct _ _ h.1,?_⟩
  intro w i
  obtain ⟨u,p,rfl⟩ := List.mem_map.mp i
  obtain ⟨a,b⟩ := h.2 u p
  obtain ⟨v,len,eq,_⟩ := buildStep col b
  exact ⟨e ▸ Profile.shell x y a,v,len,eq⟩

theorem concat {s : Cut} {x y a b : D} {q : List Nat} {z : Option D} {v w : List W}
    (d : x ≠ a) (p : v.Nodup) (r : w.Nodup) (h : Good s z q (sides x y v))
    (k : Good s z q (sides a b w)) : Good s z q (sides x y v ++ sides a b w) := by
  refine ⟨disjoint d p r,?_⟩
  intro u mem
  rcases List.mem_append.mp mem with i|i
  · exact h.2 _ i
  · exact k.2 _ i

theorem nines (z : Option D) (k : Nat) (s : Cut) :
    Good s z (List.replicate k 9) (cover z (List.replicate k 9) s) := by
  induction k generalizing s with
  | zero =>
    simp only [List.replicate_zero,cover]
    split <;> rename_i h
    · exact ⟨by simp,fun w i => by
        obtain rfl := List.mem_singleton.mp i
        exact ⟨Profile.center,(fits _ _).mpr h⟩⟩
    · exact ⟨by simp,by simp⟩
  | succ k ih =>
    let v := cover z (List.replicate k 9)
    rw [List.replicate_succ,cover]
    cases s with
    | a =>
      change Good .a z _ (sides 5 4 (v .c) ++ [])
      rw [List.append_nil]
      exact sideGood (r:=4) (ih .c) (by unfold Column; decide) rfl
    | b =>
      change Good .b z _ (sides 4 5 (v .d) ++ [])
      rw [List.append_nil]
      exact sideGood (r:=14) (ih .d) (by unfold Column; decide) rfl
    | c =>
      change Good .c z _ (sides 5 4 (v .b) ++ sides 0 9 (v .c))
      exact concat (by decide) (ih .b).1 (ih .c).1
        (sideGood (r:=14) (ih .b) (by unfold Column; decide) rfl)
        (sideGood (r:=9) (ih .c) (by unfold Column; decide) rfl)
    | d =>
      change Good .d z _ (sides 4 5 (v .a) ++ sides 9 0 (v .d))
      exact concat (by decide) (ih .a).1 (ih .d).1
        (sideGood (r:=4) (ih .a) (by unfold Column; decide) rfl)
        (sideGood (r:=9) (ih .d) (by unfold Column; decide) rfl)

def exampleSums (k : Nat) : List Nat := 17 :: List.replicate k 9

theorem validExamples (z : Option D) (k : Nat) :
    let xs := cover z (exampleSums k) .a
    xs.Nodup ∧ ∀ y ∈ xs, 0 < lead y ∧ Profile z (exampleSums k) y ∧ Reached y := by
  let v := cover z (List.replicate k 9) .c
  let xs := sides 9 8 v
  have a : cover z (exampleSums k) .a = xs := List.append_nil _
  dsimp only
  rw [a]
  have g := nines z k .c
  refine ⟨distinct _ _ g.1,?_⟩
  intro y i
  obtain ⟨w,p,rfl⟩ := List.mem_map.mp i
  obtain ⟨b,c⟩ := g.2 w p
  have e : Column .a .c 8 (9 : D).val (8 : D).val := by unfold Column; decide
  obtain ⟨u,len,eq,pos⟩ := buildStep e c
  exact ⟨show 0 < 9 by decide,Profile.shell 9 8 b,u,pos (by decide),len,
    by simpa [Cut.lo,Cut.hi] using eq⟩

theorem exampleSize (z : Option D) (k : Nat) :
    (cover z (exampleSums k) .a).length = finish z (full (k+1)) := by
  have h : clock (exampleSums k) = List.replicate (k+1) true := by
    simp [exampleSums,clock,List.map_replicate,bit,List.replicate_succ]
  rw [size,h]; rfl

#print axioms validExamples
#print axioms exampleSize
end DecimalAncestor
