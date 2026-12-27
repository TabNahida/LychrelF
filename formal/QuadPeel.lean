import QuadLink

/-! Count leading sums equal to three, including the case when the
newest layer first appears with digits other than 3 and 0. -/
namespace Quaternary
open Table
set_option maxHeartbeats 4000000
variable {x y : Tape} {w : Nat → Tape} {k n j i t m : Nat}

def Has : Nat → Tape → Prop
  | 0, _ => True
  | n+1,x => Head 3 x ∧ Has n (core x)

theorem Has.move (a : Has n x) (h : Step G x y) :
    Has n y ∧ Step G (Strip n x) (Strip n y) := by
  induction n generalizing x y with
  | zero => exact ⟨True.intro,h⟩
  | succ n ih =>
    rw [Has] at a ⊢
    obtain ⟨b,f⟩ := next3 (Or.inl rfl) a.1 h
    obtain ⟨e,d⟩ := ih a.2 f
    exact ⟨⟨b,e⟩,d⟩

theorem Has.keep (a : Has n (w i)) (h : Runs w) (v : i≤j) : Has n (w j) := by
  induction v with
  | refl => exact a
  | step v ih => exact (ih.move (h _)).1

theorem Has.join (a : Has k x) (b : Has n (Strip k x)) : Has (n+k) x := by
  induction k generalizing x with
  | zero => exact b
  | succ k ih =>
    rw [Nat.add_succ,Has]
    rw [Has] at a
    exact ⟨a.1,ih a.2 b⟩

theorem actual (a : Has k x) (h : Step G x y) (e : Has (k+1) y) :
    ∃ r, y=pads r (k+1) := by
  induction k generalizing x y with
  | zero =>
    rw [Has] at e
    exact ⟨_,padded h e.1⟩
  | succ k ih =>
    rw [Has] at a e
    obtain ⟨z,g⟩ := ih a.2 (next3 (Or.inl rfl) a.1 h).2 e.2
    exact ⟨z,(padded h e.1).trans (congrArg pad g)⟩

def Bound (n t : Nat) := ∀ {w : Nat → Tape}, Runs w → Has n (w t)

theorem noneYet : Bound 0 0 := fun _ => True.intro

theorem firstBound : Bound 1 9 := by
  intro w h
  exact ⟨nine h,True.intro⟩

theorem Bound.thenHas (b : Bound n t) (h : Runs w) (a : Has k (w i)) :
    Has (n+k) (w (i+t)) := by
  have r (j : Nat) := a.keep h (Nat.le_add_right i j)
  have g : Runs (fun j => Strip k (w (i+j))) :=
    fun j => ((r j).move (h (i+j))).2
  exact (r t).join (b g)

theorem Bound.add (b : Bound n t) (d : Bound k i) : Bound (n+k) (i+t) := by
  intro w h
  exact b.thenHas h (d h)

/-- Exclude the recurring 6435 obstruction at each of the first k depths. -/
def guard : Nat → Tree
  | 0 => .no
  | k+1 => node 31 .yes .yes .yes (guard k) .yes .yes p8

theorem noLayers (a : Endless G x) (e : ¬ Has k x) : Accept (guard k) x := by
  induction k generalizing x with
  | zero => exact False.elim (e True.intro)
  | succ k ih =>
    obtain ⟨w,rfl,h⟩ := a
    have n : Accept p9 (w 0) := escape (notBad h)
    by_cases l : 2≤(w 0).length
    · obtain ⟨a,u,b,f⟩ := split _ l
      rw [f,Accept.pair_iff] at n ⊢
      have g := inSums a b
      simp only [sums,List.mem_cons,List.not_mem_nil,or_false] at g
      rcases g with v|v|v|v|v|v|v <;> rw [v] at n ⊢ <;> try exact n
      have b3 : Head 3 (w 0) := ⟨a,u,b,f,v⟩
      have d := strip3 (Or.inl rfl) b3 (future h 0)
      have t := ih d (fun z => e ⟨b3,z⟩)
      rw [f,corePair] at t
      exact t
    rcases show (w 0).length=0 ∨ (w 0).length=1 by omega with g|g
    · rw [List.length_eq_zero_iff.mp g]
      exact .nil rfl
    · obtain ⟨a,f⟩ := List.length_eq_one_iff.mp g
      rw [f]
      exact .one ((show ∀ d : Digit, Nat.testBit 31 (d.val+1)=true by decide) a)

theorem block (n k : Nat) (b : Bound n t) (h : Runs w)
    (miss : ¬ Has (n+k) (w j)) (i : Nat) (l : i+t≤j) : Accept (guard k) (w i) :=
  noLayers (future h i) fun e => miss ((b.thenHas h e).keep h l)

end Quaternary
