import ReturnCode

/-!
Count all merge classes represented at one width by all forward orbits
of a two-loop code. Include every possible central length and every
intermediate step of a period. Widths and loop costs are in digits.
-/
namespace ReturnCensus
open Coded ReturnCode
variable {b p u v g n : Nat} [NeZero p] {a : Fin p → Frame b}

def cost (u v : Nat) : Bits → Nat
  | [] => 0
  | t :: w => (if t then v else u) + cost u v w

abbrev Key := Bits × Nat
def prepend (t : Bool) (i : Key) : Key := (t :: i.1, i.2)

/-- The second component is a growth offset, below one full return. -/
def keys (u v g n : Nat) : List Key :=
  (List.range (min g (n+1))).map (fun j => ([],j)) ++
  (if 0 < u ∧ u ≤ n then (keys u v g (n-u)).map (prepend false) else []) ++
  (if 0 < v ∧ v ≤ n then (keys u v g (n-v)).map (prepend true) else [])
termination_by n
decreasing_by all_goals omega

def total (u v g n : Nat) := (keys u v g n).length

theorem recurrence (u v g n : Nat) :
    total u v g n = min g (n+1) +
      (if 0 < u ∧ u ≤ n then total u v g (n-u) else 0) +
      (if 0 < v ∧ v ≤ n then total u v g (n-v) else 0) := by
  unfold total
  rw [keys]
  split <;> split <;> simp [Nat.add_assoc]

theorem member (hu : 0 < u) (hv : 0 < v) {w : Bits} {j : Nat} :
    (w,j) ∈ keys u v g n ↔ j < g ∧ cost u v w + j ≤ n := by
  induction w generalizing n with
  | nil =>
    rw [keys]
    split <;> split <;> simp [prepend,cost] <;> omega
  | cons t w ih =>
    rw [keys]
    cases t <;> split <;> split <;> simp [prepend,cost,ih] <;> omega

theorem nodup (u v g n : Nat) : (keys u v g n).Nodup := by
  have lift (t : Bool) {xs : List Key} (h : xs.Nodup) : (xs.map (prepend t)).Nodup :=
    List.Pairwise.map _ (by intro x y ne eq; apply ne; simpa [prepend,Prod.ext_iff] using eq) h
  induction n using Nat.strongRecOn with
  | ind n ih =>
    rw [keys,List.nodup_append,List.nodup_append]
    refine ⟨⟨?_,?_,?_⟩,?_,?_⟩
    · exact List.Pairwise.map _ (by intro x y ne eq; exact ne (congrArg Prod.snd eq))
        List.nodup_range
    · split
      · exact lift _ (ih _ (by omega))
      · simp
    · intro x hx y hy eq
      subst y
      obtain ⟨_,_,rfl⟩ := List.mem_map.mp hx
      split at hy <;> simp [prepend] at hy
    · split
      · exact lift _ (ih _ (by omega))
      · simp
    · intro x hx y hy eq
      subst y
      split at hy
      · obtain ⟨_,_,rfl⟩ := List.mem_map.mp hy
        split at hx <;> simp [prepend] at hx
      · simp at hy

def Shape (a : Fin p → Frame b) (d u v g : Nat) : Prop :=
  0 < u ∧ 0 < v ∧ 0 < g ∧
  (∀ i, width (a i) = d ∧ size (a i).zero = u ∧ size (a i).one = v) ∧
  ∀ s : Fin g, ∃ i : Fin p, (after a i.val).2 = s.val

instance (a : Fin p → Frame b) (d u v g : Nat) : Decidable (Shape a d u v g) := by
  unfold Shape
  infer_instance

variable {d : Nat}

private theorem inside (r : Frame b) (hu : size r.zero = u) (hv : size r.one = v)
    (w : Bits) (k : Nat) :
    ((r.phase k).middle (letters w)).length = size r.inner + cost u v w + k := by
  induction w with
  | nil => simp [Frame.phase,letters,Phase.middle,Pair.wrap,size,cost]; omega
  | cons t w ih =>
    have step : (r.phase k).middle (letters (t :: w)) =
        (r.block t).wrap ((r.phase k).middle (letters w)) := by cases t <;> rfl
    rw [step,Pair.wrap,List.length_append,List.length_append,ih]
    cases t <;> simp [Frame.block,cost] <;> unfold size at * <;> omega

def term (hb : 1 < b) (a : Fin p → Frame b) (w : Bits) (k t : Nat) :=
  iterate hb ((a 0).num k w) t

theorem dimensions (hb : 1 < b) (ok : Cycle a g) (s : Shape a d u v g)
    (w : Bits) (k t : Nat) :
    (digits hb (term hb a w k t)).length = d + cost u v w + k + (after a t).2 := by
  let i := (after a t).1
  have h := (valid (ok.1 i) (k+(after a t).2)).2.2.2.2.2.1
  have pos : 0 < lead (((a i).phase (k+(after a t).2)).word (letters w)) := lead_append _ _ h
  obtain ⟨e,hu,hv⟩ := s.2.2.2.1 i
  rw [term,advance hb ok,Frame.num,(correct hb _ pos).2,List.length_reverse,
      Phase.word,Pair.wrap,List.length_append,List.length_append,inside _ hu hv]
  simp only [width,size,Frame.phase] at e ⊢
  dsimp [i] at e ⊢
  omega

theorem merge (hb : 1 < b) (ok : Cycle a g) (x y : Bits) (k l t r : Nat) :
    Merge hb (term hb a x k t) (term hb a y l r) ↔ x = y ∧ k % g = l % g := by
  rw [← exact_merge hb ok]
  unfold Merge term
  constructor
  · rintro ⟨i,j,e⟩
    exact ⟨t+i,r+j,by rw [iterate_sum,iterate_sum hb _ r,e]⟩
  · rintro ⟨i,j,e⟩
    refine ⟨i+r,j+t,?_⟩
    rw [← iterate_sum,← iterate_sum,show t+(i+r)=i+(t+r) by omega,
        show r+(j+t)=j+(t+r) by omega,iterate_sum hb _ i,iterate_sum hb _ j,e]

private theorem safe (hb : 1 < b) (ok : Cycle a g) (w : Bits) (k t : Nat) :
    Lychrel hb (term hb a w k t) := by
  have h := avoids hb ok w k
  refine ⟨?_,fun r => by rw [term,← iterate_sum]; exact h.2 _⟩
  have ne := h.2 t
  unfold term
  apply Classical.byContradiction; intro bad
  rw [show iterate hb ((a 0).num k w) t = 0 by omega] at ne
  simp [digits] at ne

private theorem cancel (pos : 0 < g) {x y j k : Nat}
    (jlt : j < g) (klt : k < g) (sum : x+j=y+k) (e : x%g=y%g) : j = k := by
  let a := g - x%g
  have z (m : Nat) (h : x%g=m%g) (r : Nat) (lt : r < g) : (a+(m+r))%g=r := by
    have head : (a+m)%g=0 := by
      dsimp [a]
      rw [← Nat.add_mod_mod,← h,Nat.sub_add_cancel (Nat.le_of_lt (Nat.mod_lt x pos)),
          Nat.mod_self]
    rw [← Nat.add_assoc,Nat.add_mod,head,Nat.zero_add,Nat.mod_mod,Nat.mod_eq_of_lt lt]
  rw [← z x rfl j jlt,sum,z y e k klt]

/-- Every class is represented and no two representatives merge.
The last quantifier covers every forward iterate, at any time. -/
def Census (hb : 1 < b) (a : Fin p → Frame b) (d u v g : Nat) :=
  ∀ n : Nat, ∃ f : Fin (total u v g n) → Nat,
    (∀ i, Lychrel hb (f i) ∧ (digits hb (f i)).length = d+n ∧
      ∃ w k t, f i = term hb a w k t) ∧
    (∀ i j, Merge hb (f i) (f j) → i = j) ∧
    (∀ w k t, (digits hb (term hb a w k t)).length = d+n →
      ∃ i, Merge hb (term hb a w k t) (f i))

theorem census (hb : 1 < b) (ok : Cycle a g) (s : Shape a d u v g) :
    Census hb a d u v g := by
  intro n
  let id : Fin (total u v g n) → Key := (keys u v g n).get
  have bounds (i) :
      (id i).2 < g ∧ cost u v (id i).1 + (id i).2 ≤ n :=
    (member s.1 s.2.1).mp (List.get_mem _ i)
  have injective : Function.Injective id := by
    intro i j eq
    apply Fin.ext
    rcases Nat.lt_trichotomy i.val j.val with lt|e|gt
    · exact (List.pairwise_iff_getElem.mp (nodup u v g n) _ _ i.isLt j.isLt lt eq).elim
    · exact e
    · exact (List.pairwise_iff_getElem.mp (nodup u v g n) _ _ j.isLt i.isLt gt eq.symm).elim
  let offset (i) : Fin g := ⟨(id i).2,(bounds i).1⟩
  let time (i) := (Classical.choose (s.2.2.2.2 (offset i))).val
  have reached (i) : (after a (time i)).2 = (id i).2 :=
    Classical.choose_spec (s.2.2.2.2 (offset i))
  let left (i) := n - cost u v (id i).1 - (id i).2
  have balance (i) : left i + (id i).2 + cost u v (id i).1 = n := by
    have := (bounds i).2
    unfold left
    omega
  refine ⟨fun i => term hb a (id i).1 (left i) (time i),?_,?_,?_⟩
  · intro i
    refine ⟨safe hb ok _ _ _,?_,_,_,_,rfl⟩
    rw [dimensions hb ok s,reached]
    have := balance i
    omega
  · intro i j eq
    obtain ⟨w,e⟩ := (merge hb ok _ _ _ _ _ _).mp eq
    apply injective
    refine Prod.ext w (cancel s.2.2.1 (bounds i).1 (bounds j).1 ?_ e)
    have u₀ := balance i
    rw [w] at u₀
    have := balance j
    omega
  · intro w k t len
    rw [dimensions hb ok s] at len
    let z := (after a t).2
    have eq : cost u v w + k + z = n := by unfold z; omega
    have r : (w,z%g) ∈ keys u v g n :=
      (member s.1 s.2.1).mpr ⟨Nat.mod_lt _ s.2.2.1, by have := Nat.mod_le z g; omega⟩
    obtain ⟨i,hi⟩ := List.mem_iff_get.mp r
    change id i = _ at hi
    refine ⟨i,(merge hb ok _ _ _ _ _ _).mpr ?_⟩
    have spare : left i = k + g * (z/g) := by
      have one := balance i
      rw [hi] at one
      simp only at one
      have := Nat.mod_add_div z g
      omega
    rw [hi,spare,Nat.add_mul_mod_self_left]
    exact ⟨rfl,rfl⟩

#print axioms ReturnCensus.recurrence
#print axioms ReturnCensus.census
end ReturnCensus
