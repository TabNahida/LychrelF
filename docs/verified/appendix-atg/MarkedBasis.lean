import MarkedBlock

/-!
A concrete row basis for arbitrary families of prefixes and suffixes.
Invalid paths may have tag none, giving a zero row or column. Equal
tags can occur with any multiplicity. The seam list is duplicate free.
-/
namespace Marked
variable {S R C K : Type} [DecidableEq S]
abbrev Tag (S : Type) := S × Bool

def entry (u v : Tag S) : Bool := decide (u.1 = v.1) && (u.2 || v.2)
def value : Option (Tag S) → Option (Tag S) → Bool
  | some a, some b => entry a b
  | _, _ => false

def part (a : S → Block) (s : S) : List (Tag S) :=
  (if (a s).plain then [(s,false)] else []) ++
  (if (a s).marked then [(s,true)] else [])

def basis (a : S → Block) (seams : List S) := seams.flatMap (part a)
def dimension (a : S → Block) (seams : List S) := (seams.map (fun s => (a s).rank)).sum

variable {a : S → Block} {seams : List S} {s : S} {i j : Bool}

/-- The four flags are reachability statements. No assumption about
    the number of paths carrying a tag enters this formulation. -/
structure Covers (a : S → Block) (seams : List S)
    (left : R → Option (Tag S)) (right : C → Option (Tag S)) : Prop where
  all : ∀ s, (∃ i, (a s).left i = true) → s ∈ seams
  rows : ∀ s i, (a s).left i = true ↔ ∃ r, left r = some (s,i)
  cols : ∀ s j, (a s).right j = true ↔ ∃ c, right c = some (s,j)

omit [DecidableEq S] in
theorem member : (s,i) ∈ basis a seams ↔ s ∈ seams ∧ (a s).keep i = true := by
  simp only [basis,List.mem_flatMap]
  have loc (k : S) : (s,i) ∈ part a k ↔ s=k ∧ (a k).keep i = true := by
    cases i <;> unfold part <;> split <;> split <;> simp_all [Block.keep]
  simp only [loc]
  constructor
  · rintro ⟨k,h,rfl,e⟩; exact ⟨h,e⟩
  · rintro ⟨h,e⟩; exact ⟨s,h,rfl,e⟩

omit [DecidableEq S] in
theorem distinct (h : seams.Nodup) : (basis a seams).Nodup := by
  induction seams with
  | nil => simp [basis]
  | cons s ss ih =>
    have e := List.nodup_cons.mp h
    have n := ih e.2
    have w (i : Bool) : (s,i) ∉ basis a ss := fun x => e.1 (member.mp x).1
    change (part a s ++ basis a ss).Nodup
    unfold part
    split <;> split <;> simp [List.nodup_cons,n,w]

omit [DecidableEq S] in
theorem cardinal (a : S → Block) (seams : List S) :
    (basis a seams).length = dimension a seams := by
  induction seams with
  | nil => simp [basis,dimension]
  | cons s ss ih =>
    have k : (part a s).length = (a s).rank := by
      rw [← Block.count]
      unfold part
      split <;> split <;> simp_all
    change (part a s ++ basis a ss).length = _
    rw [List.length_append,k,ih]
    simp [dimension]

variable {left : R → Option (Tag S)} {right : C → Option (Tag S)}

omit [DecidableEq S] in
theorem source (h : Covers a seams left right) {u : Tag S}
    (inB : u ∈ basis a seams) : ∃ r, left r = some u := by
  obtain ⟨s,i⟩ := u
  exact (h.rows s i).mp ((a s).origin i (member.mp inB).2)

/-- Every row is zero or literally equal to a selected row. -/
theorem spans (h : Covers a seams left right) (r : R) :
    (∀ c, value (left r) (right c) = false) ∨
    ∃ u ∈ basis a seams, ∀ c, value (left r) (right c) = value (some u) (right c) := by
  cases e : left r with
  | none => exact Or.inl (fun c => by cases right c <;> rfl)
  | some z =>
    obtain ⟨s,i⟩ := z
    have l := (h.rows s i).mpr ⟨_,e⟩
    rcases (a s).cover i l with v | ⟨u,v⟩
    · left
      intro c
      cases w : right c with
      | none => rfl
      | some z =>
        obtain ⟨t,j⟩ := z
        by_cases eq : s=t
        · subst t
          simpa [value,entry] using v j ((h.cols s j).mpr ⟨_,w⟩)
        · simp [value,entry,eq]
    · refine Or.inr ⟨(s,(a s).rep i),member.mpr ⟨h.all s ⟨i,l⟩,u⟩,?_⟩
      intro c
      cases w : right c with
      | none => rfl
      | some z =>
        obtain ⟨t,j⟩ := z
        by_cases eq : s=t
        · subst t
          simpa [value,entry] using v j ((h.cols s j).mpr ⟨_,w⟩)
        · simp [value,entry,eq]

/-- Sum of scaled rows evaluated in one column. An entry 0 or 1
    discards or includes the coefficient, respectively. -/
def dot (z : K) (add : K → K → K) (c : Tag S → K) (y : Option (Tag S)) :
    List (Tag S) → K
  | [] => z
  | u::us => if value (some u) y then add (c u) (dot z add c y us) else dot z add c y us

variable (z : K) (add : K → K → K) (c : Tag S → K)

theorem skip {t : S} (ne : s ≠ t) (tail : List (Tag S)) :
    dot z add c (some (s,j)) (part a t ++ tail) = dot z add c (some (s,j)) tail := by
  unfold part
  split <;> split <;> simp [dot,value,entry,Ne.symm ne]

theorem empty (h : s ∉ seams) : dot z add c (some (s,j)) (basis a seams) = z := by
  induction seams with
  | nil => rfl
  | cons t ts ih =>
    simp only [List.mem_cons,not_or] at h
    change dot _ _ _ _ (part a t ++ basis a ts) = _
    rw [skip z add c h.1,ih h.2]

theorem isolate (h : seams.Nodup) (e : s ∈ seams) :
    dot z add c (some (s,j)) (basis a seams) =
      (a s).evaluate z add (fun i => c (s,i)) j := by
  induction seams with
  | nil => contradiction
  | cons t ts ih =>
    obtain ⟨ne,ok⟩ := List.nodup_cons.mp h
    change dot _ _ _ _ (part a t ++ basis a ts) = _
    by_cases eq : s=t
    · subst t
      have u := empty (a:=a) (j:=j) z add c ne
      unfold part
      cases j <;> split <;> split <;> simp_all [dot,value,entry,Block.evaluate]
    · rw [skip z add c eq]
      exact ih ok ((List.mem_cons.mp e).resolve_left eq)

/-- The selected rows are independent over every field. The only
    scalar law used in the proof is the right identity of addition. -/
theorem independent (zero : ∀ x, add x z = x)
    (h : Covers a seams left right) (distinct : seams.Nodup)
    (vanish : ∀ v, dot z add c (right v) (basis a seams) = z)
    {u : Tag S} (hu : u ∈ basis a seams) : c u = z := by
  obtain ⟨s,i⟩ := u
  obtain ⟨inc,ok⟩ := member.mp hu
  apply (a s).independent z add zero (fun i => c (s,i)) _ i ok
  intro j e
  obtain ⟨v,t⟩ := (h.cols s j).mp e
  rw [← isolate z add c distinct inc,←t]
  exact vanish v

#print axioms Marked.member
#print axioms Marked.distinct
#print axioms Marked.cardinal
#print axioms Marked.source
#print axioms Marked.spans
#print axioms Marked.isolate
#print axioms Marked.independent
end Marked
