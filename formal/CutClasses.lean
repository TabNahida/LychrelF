import CutMeeting

/-! Labels of the trajectory classes are in bijection with ordered lists
of integers at least seven whose sum leaves at least seven digits. -/
namespace PowerCuts.Strip
variable {p q : Nat} {s : Strip}
set_option maxHeartbeats 1700000

def weights (p q : Nat) : Strip → List Nat
  | tip g => [weight p g q]
  | add g h s => weight p g h :: s.weights h q

theorem swapWeight (p g q : Nat) : weight q g p = weight p g q := by
  unfold weight; omega

theorem weightsPut (p h g q : Nat) (s : Strip) :
    (s.put h g).weights p q = s.weights p h ++ [weight h g q] := by
  induction s generalizing p <;> simp_all [weights,put]

theorem innerPut (p h g : Nat) (s : Strip) :
    (s.put h g).inner p = s.weights p h := by
  induction s generalizing p <;> simp_all [inner,weights,put]

theorem weightsFlip (p q : Nat) (s : Strip) :
    s.flip.weights q p = (s.weights p q).reverse := by
  induction s generalizing p with
  | tip g => simp [flip,weights,swapWeight p g q]
  | add g h s ih => simp [flip,weights,weightsPut,ih,swapWeight p g h]

theorem weightsSize (p q : Nat) (s : Strip) :
    (s.weights p q).length % 2 = if s.even then 0 else 1 := by
  induction s generalizing p with
  | tip => rfl
  | add g h s ih =>
    have u := ih h
    cases e : s.even <;> simp [weights,even,e] at u ⊢ <;> omega

theorem weightsLast (p : Nat) (s : Strip) :
    s.weights p 1 = s.inner p ++ [s.last p] := by
  induction s generalizing p <;> simp_all [weights,inner,last]

theorem outer {g h : Nat} (v : (add g h s).Valid) :
    (add g h s).weights 1 1 =
    weight 1 g h :: ((add g h s).key ++ [weight 1 g h]) := by
  rw [weights,weightsLast,ends v,key]

def reflect (l : List Nat) := l ++ l.reverse

theorem reflectInj {l r : List Nat} (e : reflect l = reflect r) : l=r := by
  have len := congrArg List.length e
  simp [reflect] at len
  have u := congrArg (List.take l.length) e
  unfold reflect at u
  rw [List.take_left,List.take_left' (by omega : r.length=l.length)] at u
  exact u

theorem splitKey {g h : Nat} (v : (add g h s).Valid) :
    ∃ l, (add g h s).key = reflect l := by
  let u := add g h s
  have e := weightsFlip 1 1 u
  have m := weightsSize 1 1 u
  rw [v.mirror,outer v,List.reverse_cons,List.reverse_append] at e
  have pal : u.key = u.key.reverse := by
    simp at e
    exact e
  rw [outer v,v.pairs] at m
  change ((u.key ++ [weight 1 g h]).length+1)%2 = _ at m
  simp only [List.length_append,List.length_cons,List.length_nil,↓reduceIte] at m
  refine ⟨u.key.take (u.key.length/2),?_⟩
  unfold reflect
  rw [List.reverse_take,← pal,show u.key.length-u.key.length/2=u.key.length/2 by omega,
    List.take_append_drop]

def Fits (d : Nat) (l : List Nat) :=
  (∀ a ∈ l, 7 ≤ a) ∧ l.sum+7 ≤ d

theorem necessity (v : s.Valid) :
    ∃ l, Fits (s.span+4) l ∧ s.key = reflect l := by
  cases s with
  | tip => have := v.pairs; simp [even] at this
  | add g h s =>
    obtain ⟨l,e⟩ := splitKey v
    refine ⟨l,⟨?_,?_⟩,e⟩
    · intro a o
      exact floors v a (by rw [e]; exact List.mem_append_left _ o)
    · have z := balance v
      rw [e,reflect,List.sum_append,List.sum_reverse] at z
      unfold weight at z
      omega

theorem goodPut (s : Strip) (p h g q : Nat) :
    (s.put h g).good p q ↔ s.good p h ∧ 0 < h+q+g := by
  induction s generalizing p <;> simp_all [put,good,and_assoc]

/-- Combine a pair with a smaller symmetric strip, or finish at the center. -/
theorem build (small : p ≤ 1) (d : Nat) (large : 7 ≤ d)
    (l : List Nat) (parts : ∀ a ∈ l, 7 ≤ a) :
    ∃ s : Strip, s.even = true ∧ s.flip=s ∧ s.good p p ∧
      s.weights p p = reflect (d::l) := by
  induction l generalizing p d with
  | nil =>
    let h := (d-6-p)%2
    let g := (d-6-p)/2
    have ok : 0 < p+h+g := by omega
    have eq : weight p g h = d := by unfold weight; omega
    refine ⟨add g h (tip g),rfl,rfl,⟨ok,by rw [good]; omega⟩,?_⟩
    simp [weights,reflect,swapWeight p g h,eq]
  | cons a l ih =>
    let h := (d-6-p)%2
    let g := (d-6-p)/2
    have ok : 0 < p+h+g := by omega
    have eq : weight p g h = d := by unfold weight; omega
    obtain ⟨s,e,m,x,y⟩ := ih (show h ≤ 1 by omega) a (parts a (by simp))
      (fun n u => parts n (by simp [u]))
    refine ⟨add g h (s.put h g),?_,?_,?_,?_⟩
    · simp [even,putEven,e]
    · rw [flip,flipPut,m,put]
    · rw [good,goodPut]; exact ⟨ok,x,by omega⟩
    · rw [weights,weightsPut,y,swapWeight p g h,eq]
      simp [reflect]

theorem realize {d : Nat} {l : List Nat} (fit : Fits d l) :
    ∃ s : Strip, s.Valid ∧ s.span+4=d ∧ s.key=reflect l := by
  obtain ⟨parts,len⟩ := fit
  let n := d-l.sum
  obtain ⟨s,e,m,x,y⟩ := build (Nat.le_refl 1) n (by omega) l parts
  have v : s.Valid := ⟨m,e,x⟩
  cases s with
  | tip => simp [even] at e
  | add g h s =>
    rw [outer v,reflect,List.reverse_cons,List.cons_append,List.cons.injEq] at y
    have label : (add g h s).key = reflect l := by
      have a := y.2
      rw [y.1,← List.append_assoc] at a
      exact List.append_cancel_right a
    have z := balance v
    rw [label,y.1,reflect,List.sum_append,List.sum_reverse] at z
    exact ⟨_,v,by omega,label⟩

#print axioms necessity
#print axioms realize
end PowerCuts.Strip
