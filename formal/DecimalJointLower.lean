import DecimalJointUpper

/-!
The two constructions use the same sums but disjoint first digits,
3 for width-preserving input and 1 when the input is shorter.
-/
namespace DecimalAncestor.Rise
open Coded ImagePairs
set_option maxHeartbeats 1000000

theorem wide (z : Option D) (k : Nat) :
    let xs := cover z (sums k) .a
    xs.Nodup ∧ ∀ y ∈ xs, lead y=3 ∧ Profile z (sums k) y ∧ Reached y := by
  let v := cover z (List.replicate k 9) .c
  let xs := sides 3 2 v
  have a : cover z (sums k) .a = xs := List.append_nil _
  dsimp only
  rw [a]
  have g := nines z k .c
  refine ⟨distinct _ _ g.1,?_⟩
  intro y i
  obtain ⟨w,p,rfl⟩ := List.mem_map.mp i
  obtain ⟨b,c⟩ := g.2 w p
  have e : Column .a .c 2 (3 : D).val (2 : D).val := by unfold Column; decide
  obtain ⟨u,len,eq,pos⟩ := buildStep e c
  exact ⟨rfl,Profile.shell 3 2 b,u,pos (by decide),len,
    by simpa [Cut.lo,Cut.hi] using eq⟩

theorem wideSize (z : Option D) (k : Nat) :
    (cover z (sums k) .a).length = finish z (full (k+1)) := by
  have h : clock (sums k) = List.replicate (k+1) true := by
    simp [sums,clock,List.map_replicate,bit,List.replicate_succ]
  rw [size,h]; rfl

def Proper (n N : Nat) := 10^(n-1) ≤ N ∧ N < 10^n

theorem target (z : Option D) (k : Nat) :
    Proper (span (middle z) (sums k)) (image (middle z) (sums k)) := by
  have existsWord (j : Nat) : ∃ w, Profile z (List.replicate j 9) w := by
    induction j with
    | zero => exact ⟨middle z,Profile.center⟩
    | succ j ih =>
      obtain ⟨w,h⟩ := ih
      exact ⟨_,Profile.shell 9 0 h⟩
  obtain ⟨w,h⟩ := existsWord k
  have size : span (middle z) (sums k) = w.length+2 := by
    have := profileWidth h
    simp only [sums,span,List.length_cons] at *
    omega
  have b := EndpointGrowth.word_bound (by decide : 1<10) w
  have c := EndpointGrowth.word_bound (by decide : 1<10) w.reverse
  rw [List.length_reverse] at c
  unfold Proper
  rw [size,sums,image,←profileWidth h,←profileImage h]
  rw [show w.length+2-1=w.length+1 by omega,Nat.pow_succ,Nat.pow_succ,Nat.pow_succ]
  have := Nat.pow_pos (n:=w.length) (by decide : 0<10)
  unfold layer mirrorSum
  omega

def Hit (n : Nat) :=
  ∃ (N : Nat) (ys : List W), Proper n N ∧ ys.Nodup ∧ ys.length=joint n ∧
    ∀ y ∈ ys, 0 < lead y ∧ y.length=n ∧ mirrorSum y=N ∧ Parent y

theorem together {z : Option D} {k m n : Nat} (h : Fan .c 1 z (sums k) m)
    (len : span (middle z) (sums k)=n)
    (counts : finish z (full (k+1))+m=joint n) : Hit n := by
  obtain ⟨ys,l,nd,mem⟩ := h
  obtain ⟨nd',mem'⟩ := wide z k
  have high (y : W) (i : y ∈ ys) : lead y=1 := by
    obtain ⟨w,rfl,_⟩ := tail (mem y i).2
    rfl
  refine ⟨image (middle z) (sums k),cover z (sums k) .a ++ ys,len ▸ target z k,?_,?_,?_⟩
  · refine List.nodup_append.mpr ⟨nd',nd,?_⟩
    intro y i u j eq
    have := (mem' y i).1
    have := high u j
    subst u
    omega
  · rw [List.length_append,l,wideSize,counts]
  · intro y i
    rcases List.mem_append.mp i with j|j
    · obtain ⟨a,b,c⟩ := mem' y j
      exact ⟨by omega,(profileWidth b).trans len,profileImage b,Or.inl c⟩
    · obtain ⟨b,c⟩ := mem y j
      exact ⟨by rw [high _ j];decide,(profileWidth b).trans len,profileImage b,Or.inr c⟩

theorem hitEven (k : Nat) : Hit (2*(k+2)) := by
  apply together (longEven k)
  · simp [span,sums,middle]
  · rw [jointEven _ (by omega)]
    have e := fullEven (k:=k+2) (by omega)
    simp only [finish]
    rw [e,show k+2-2=k by omega]

theorem hitOdd (k : Nat) : Hit (2*(k+2)+1) := by
  apply together (longOdd (k+1))
  · simp [span,sums,middle]
  · rw [jointOdd _ (by omega)]
    have h := centerCount (k+1)
    have r : reduce (k+2)=loss (k+1) := by
      rw [reduce,show k+2-1=k+1 by omega]
      split
      · rfl
      · unfold loss;split <;> omega
    rw [r,show k+2-1=k+1 by omega]
    rw [← h]
    exact (Nat.add_sub_cancel_right _ _).symm.trans (by rw [Nat.add_right_comm])

theorem three : Hit 3 := by
  refine ⟨484,[[2,4,2],[1,4,3]],by unfold Proper;decide,by decide,by decide,?_⟩
  intro y i
  rcases List.mem_cons.mp i with rfl|i
  · exact ⟨by decide,rfl,by decide,Or.inl ⟨[2,2,0],by decide,rfl,by decide⟩⟩
  · obtain rfl := List.mem_singleton.mp i
    exact ⟨by decide,rfl,by decide,Or.inr ⟨[4,3],[4,9],rfl,by decide,rfl,by decide⟩⟩

theorem attainedAll {n : Nat} (h : 0 < n) : Hit n := by
  by_cases low : n ≤ 2
  · rcases show n=1 ∨ n=2 by omega with rfl|rfl
    · refine ⟨4,[[2]],by unfold Proper;decide,by decide,by decide,?_⟩
      intro y i
      obtain rfl := List.mem_singleton.mp i
      exact ⟨by decide,rfl,by decide,Or.inl ⟨[1],by decide,rfl,by decide⟩⟩
    · refine ⟨22,[[1,1]],by unfold Proper;decide,by decide,by decide,?_⟩
      intro y i
      obtain rfl := List.mem_singleton.mp i
      exact ⟨by decide,rfl,by decide,Or.inl ⟨[1,0],by decide,rfl,by decide⟩⟩
  by_cases mid : n=3
  · rw [mid];exact three
  by_cases even : n%2=0
  · rw [show n=2*(n/2-2+2) by omega]
    exact hitEven _
  · rw [show n=2*(n/2-2+2)+1 by omega]
    exact hitOdd _

#print axioms attainedAll
end DecimalAncestor.Rise
