import EvenEntrance

/-!
Rank certificates for the five-digit part of the inverse orbit of A_1
in any even base. After a permutation, the natural cut has a diagonal
and one off-diagonal block of the same form at half the base. The
paired cut factors through the doubling parameter and contains its
identity submatrix.
-/

namespace EntranceTensor
open Ordinary PowerBases PowerAncestors PowerCount EvenEntrance

variable {b u v w z c t h : Nat}

def level (b t : Nat) := 2 ≤ t ∧ ∃ j : Nat, b = t*2^j

theorem level.bound (ht : level b t) : t ≤ b := by
  obtain ⟨_,j,rfl⟩ := ht
  exact Nat.le_mul_of_pos_right _ (Nat.two_pow_pos j)

/-- The paired flattening, using original digit order on both axes. -/
def paired (b u z v w : Nat) := level b (u+z+1) ∧ v+w+(u+z+1)+1 = 2*b

theorem membership (hb : 1 < b) (even : b%2 = 0) (ok : canonical b [u,v,c,w,z]) :
    visitsA b (read b [u,v,c,w,z]) ↔ c = b-1 ∧ paired b u z v w := by
  constructor
  · rintro ⟨hn,t,hit⟩
    have H := (even_ancestors hb even hn t).mp (hit.trans (start_value b))
    match t with
    | 0 =>
      have valid : canonical b (start b) := by simp [canonical,start,allowed]; omega
      have bad := same_word hb ok valid H
      simp [start] at bad
    | 1 =>
      obtain ⟨_,_,_,_,_,_,valid,e,_⟩ := H
      have bad := same_word hb ok valid e
      simp at bad
    | j+2 =>
      obtain ⟨s,a,d,e,f,size,valid,eq,s0,s1⟩ := H
      have same := same_word hb ok valid eq
      simp [five] at same
      have pos : 0 < u := ok.2
      exact ⟨by omega,⟨by omega,j,by rwa [show u+z+1 = s by omega]⟩,by omega⟩
  · rintro ⟨rfl,⟨_,j,size⟩,s⟩
    have H : layer b (j+2) (read b [u,v,b-1,w,z]) :=
      ⟨_,u,v,w,z,size,ok,rfl,rfl,s⟩
    exact ⟨positive hb H,j+2,(reaches hb H).trans (start_value b).symm⟩

/-- The level variable factors the paired matrix. -/
theorem paired_factor (b u z v w : Nat) :
    paired b u z v w ↔ ∃ t, level b t ∧ u+z+1 = t ∧ v+w+t+1 = 2*b := by
  exact ⟨fun h => ⟨_,h.1,rfl,h.2⟩,by rintro ⟨_,ht,rfl,e⟩; exact ⟨ht,e⟩⟩

/-- For each allowed level take the outer pair (1,t-2) and inner
pair (b-1,b-t). The resulting submatrix is the identity. -/
theorem paired_minor {s : Nat} (hs : level b s) (ht : level b t) :
    canonical b [1,b-1,b-1,b-t,s-2] ∧ (paired b 1 (s-2) (b-1) (b-t) ↔ s = t) := by
  have := hs.bound
  have := ht.bound
  have := hs.1
  have := ht.1
  constructor
  · simp [canonical,allowed]; omega
  · unfold paired
    rw [show 1+(s-2)+1 = s by omega,and_iff_right hs]
    omega

abbrev Pair := Nat × Nat
def axis (b : Nat) (p : Pair) := 0 < p.1 ∧ p.1 < b ∧ p.2 < b

/-- Column (x,y) encodes the two low digits (b-1-y,b-1-x). -/
def entry (b : Nat) (p q : Pair) :=
  ∃ t, level b t ∧ q.1+t = p.1+b ∧ q.2+b = p.2+t

variable {p q : Pair}

theorem natural_cut (hb : 1 < b) (even : b%2 = 0) (hp : axis b p) (hq : axis b q) :
    visitsA b (read b [p.1,p.2,b-1,b-1-q.2,b-1-q.1]) ↔ entry b p q := by
  unfold axis at hp hq
  rw [membership hb even (by simp [canonical,allowed]; omega), and_iff_right rfl,paired_factor]
  constructor
  · rintro ⟨t,ht,eq,d⟩
    exact ⟨t,ht,by omega,by omega⟩
  · rintro ⟨t,ht,eq,d⟩
    exact ⟨t,ht,by omega,by omega⟩

theorem diagonal (hb : 1 < b) (p : Pair) : entry b p p :=
  ⟨b,⟨hb,0,by simp⟩,rfl,rfl⟩

theorem half_block (pos : 0 < h) (hp : axis (2*h) p) (hq : axis (2*h) q) :
    entry (2*h) p q ↔ p = q ∨
      (p.1 < h ∧ h ≤ p.2 ∧ h < q.1 ∧ q.2 < h ∧
       entry h (p.1,p.2-h) (q.1-h,q.2)) := by
  unfold axis at hp hq
  constructor
  · rintro ⟨t,⟨ht,j,s⟩,u,v⟩
    cases j with
    | zero =>
      simp only [Nat.pow_zero,Nat.mul_one] at s
      left
      exact Prod.ext (by omega) (by omega)
    | succ j =>
      rw [Nat.pow_succ,← Nat.mul_assoc] at s
      have level' : level h t := ⟨ht,j,by omega⟩
      have lim := level'.bound
      right
      exact ⟨by omega,by omega,by omega,by omega,t,level',by simp; omega,by simp; omega⟩
  · rintro (rfl|⟨_,_,_,_,t,⟨ht,j,s⟩,u,v⟩)
    · exact diagonal (by omega) _
    · simp only at u v
      refine ⟨t,⟨ht,j+1,?_⟩,by omega,by omega⟩
      rw [Nat.pow_succ,← Nat.mul_assoc,← s,Nat.mul_comm]

def enumeration (b : Nat) := (List.range (b-1)).flatMap fun i =>
  (List.range b).map fun j => (i+1,j)

theorem enumerated (b : Nat) (p : Pair) : p ∈ enumeration b ↔ axis b p := by
  simp only [enumeration,List.mem_flatMap,List.mem_range,List.mem_map]
  constructor
  · rintro ⟨i,hi,j,hj,rfl⟩
    simp [axis]; omega
  · intro h
    unfold axis at h
    exact ⟨p.1-1,by omega,p.2,h.2.2,Prod.ext (by simp; omega) rfl⟩

theorem full_axis (b : Nat) :
    (enumeration b).Nodup ∧ (enumeration b).length = (b-1)*b := by
  constructor
  · apply List.pairwise_flatMap.mpr
    constructor
    · intro i _
      apply List.pairwise_map.mpr
      apply List.Pairwise.imp_of_mem _ List.nodup_range
      intro j k _ _ diff eq
      exact diff (Prod.mk.inj eq).2
    · apply List.Pairwise.imp_of_mem _ List.nodup_range
      intro i j _ _ diff x hx y hy eq
      obtain ⟨u,_,rfl⟩ := List.mem_map.mp hx
      obtain ⟨v,_,rfl⟩ := List.mem_map.mp hy
      exact diff (Nat.succ.inj (Prod.mk.inj eq).1)
  · have h (k : Nat) : ((List.range k).flatMap fun i =>
        (List.range b).map fun j => (i+1,j)).length = k*b := by
      induction k with
      | zero => simp
      | succ k ih => simp [List.range_succ,List.flatMap_append,ih,Nat.succ_mul]
    exact h _

variable {K : Type} [Zero K] [Add K]

/-- A linear combination of rows of a zero-one matrix evaluated in
a single column. Only the two additive identity laws are needed. -/
noncomputable def combination (b : Nat) (f : Pair → K) (q : Pair) (l : List Pair) : K :=
  by
    classical
    exact l.foldr (fun p acc => if entry b p q then f p + acc else acc) 0

theorem vanishes (zero : ∀ x : K, 0+x=x) (f : Pair → K) (l : List Pair)
    (h : ∀ p ∈ l, entry b p q → f p = 0) : combination b f q l = 0 := by
  induction l with
  | nil => rfl
  | cons p ps ih =>
    have tail := ih (fun r hr => h r (List.mem_cons_of_mem _ hr))
    simp only [combination,List.foldr_cons] at tail ⊢
    rw [tail]
    split
    · rename_i he
      rw [h p (by simp) he,zero]
    · rfl

theorem isolate (hb : 1 < b) (zero : ∀ x : K, 0+x=x) (add : ∀ x : K, x+0=x)
    (f : Pair → K) (l : List Pair) (dups : l.Nodup) (present : q ∈ l)
    (h : ∀ p ∈ l, p ≠ q → entry b p q → f p = 0) :
    combination b f q l = f q := by
  induction l with
  | nil => simp at present
  | cons p ps ih =>
    obtain ⟨diff,ok⟩ := List.nodup_cons.mp dups
    have restriction : ∀ r ∈ ps, r ≠ q → entry b r q → f r = 0 :=
      fun r m => h r (List.mem_cons_of_mem _ m)
    rcases List.mem_cons.mp present with rfl|mem
    · have tail := vanishes (b:=b) (q:=q) zero f ps (fun r hr =>
        restriction r hr (fun e => diff (e ▸ hr)))
      simp only [combination,List.foldr_cons] at tail ⊢
      rw [tail,ite_eq_left (diagonal hb q),add]
    · have tail := ih ok mem restriction
      simp only [combination,List.foldr_cons] at tail ⊢
      rw [tail]
      split
      · rename_i he
        rw [h p (by simp) (fun e => diff (e.symm ▸ mem)) he,zero]
      · rfl

/-- Every linear dependence between the (b-1)*b rows is trivial.
In particular the rank statement holds over fields of all characteristics. -/
theorem independent (pos : 0 < h) (zero : ∀ x : K, 0+x=x) (add : ∀ x : K, x+0=x)
    (f : Pair → K)
    (rel : ∀ q, axis (2*h) q → combination (2*h) f q (enumeration (2*h)) = 0) :
    ∀ q, axis (2*h) q → f q = 0 := by
  have pivot (q : Pair) (hq : axis (2*h) q)
      (small : ∀ p, axis (2*h) p → p.1 < h → h < q.1 → f p = 0) : f q = 0 := by
    have eq := isolate (b:=2*h) (q:=q) (by omega) zero add f _ (full_axis _).1
      ((enumerated _ _).mpr hq) (by
        intro p mem diff edge
        have hp := (enumerated _ _).mp mem
        obtain ⟨j,_,k,_⟩ := ((half_block pos hp hq).mp edge).resolve_left diff
        exact small p hp j k)
    exact eq.symm.trans (rel q hq)
  intro q hq
  exact pivot q hq (fun p hp left _ => pivot p hp (fun _ _ _ _ => by omega))

/-- The paired rank has one pivot for each displayed power. -/
def levels (q m : Nat) :=
  if q = 1 then (List.range m).map (fun i => 2^(i+1))
  else (List.range (m+1)).map (fun i => q*2^i)

theorem level_count {k m : Nat} (odd : k%2 = 1) (size : b = k*2^m) :
    (levels k m).Nodup ∧ (levels k m).length = (if k = 1 then m else m+1) ∧
    ∀ t, t ∈ levels k m ↔ level b t := by
  have pos : 0 < k := by omega
  have distinct {i j : Nat} (ne : i ≠ j) : (2:Nat)^i ≠ 2^j := by
    rcases Nat.lt_trichotomy i j with h|h|h
    · exact Nat.ne_of_lt ((Nat.pow_lt_pow_iff_right (by decide)).mpr h)
    · exact False.elim (ne h)
    · exact Ne.symm (Nat.ne_of_lt ((Nat.pow_lt_pow_iff_right (by decide)).mpr h))
  have powers (t : Nat) :
      level b t ↔ 2 ≤ t ∧ ∃ i, i ≤ m ∧ t = k*2^i := by
    constructor
    · rintro ⟨ht,j,eq⟩
      have h := factor odd (size.symm.trans eq)
      exact ⟨ht,m-j,by omega,h.2⟩
    · rintro ⟨ht,i,hi,rfl⟩
      exact ⟨ht,m-i,scale size hi⟩
  by_cases one : k = 1
  · subst k
    rw [levels,ite_eq_left (rfl : (1:Nat) = 1),ite_eq_left (rfl : (1:Nat) = 1),List.length_map,List.length_range]
    refine ⟨?_,rfl,?_⟩
    · apply List.pairwise_map.mpr
      apply List.Pairwise.imp_of_mem _ List.nodup_range
      intro i j _ _ ne
      exact distinct (by omega)
    intro t
    rw [powers,List.mem_map]
    constructor
    · rintro ⟨i,hi,rfl⟩
      have := List.mem_range.mp hi
      exact ⟨by rw [Nat.pow_succ]; have := Nat.two_pow_pos i; omega,
             i+1,by omega,by simp⟩
    · rintro ⟨ht,i,hi,rfl⟩
      cases i with
      | zero => simp at ht
      | succ i => exact ⟨i,List.mem_range.mpr (by omega),by simp⟩
  · rw [levels,ite_eq_right one,ite_eq_right one,List.length_map,List.length_range]
    refine ⟨?_,rfl,?_⟩
    · apply List.pairwise_map.mpr
      apply List.Pairwise.imp_of_mem _ List.nodup_range
      intro i j _ _ ne eq
      exact distinct ne (Nat.mul_left_cancel pos eq)
    intro t
    rw [powers,List.mem_map]
    constructor
    · rintro ⟨i,hi,rfl⟩
      have := List.mem_range.mp hi
      have := Nat.le_mul_of_pos_right k (Nat.two_pow_pos i)
      exact ⟨by omega,i,by omega,rfl⟩
    · rintro ⟨ht,i,hi,rfl⟩
      exact ⟨i,List.mem_range.mpr (by omega),rfl⟩

#print axioms EntranceTensor.membership
#print axioms EntranceTensor.paired_factor
#print axioms EntranceTensor.paired_minor
#print axioms EntranceTensor.level_count
#print axioms EntranceTensor.natural_cut
#print axioms EntranceTensor.half_block
#print axioms EntranceTensor.full_axis
#print axioms EntranceTensor.independent

end EntranceTensor
