import MarkedBasis

/-!
Apply the block calculation to a tensor of walks. Each side of the split
is nonempty. Repeated arc occurrences may carry identical local data.
The two families may be indexed by any row and column sets.
-/
namespace Marked
variable {V R C : Type}

structure Arc (V : Type) where
  src : V
  dst : V
  mark : Bool

structure Side (V : Type) where
  head : Arc V
  rest : List (Arc V)

def Side.arcs (p : Side V) := p.head :: p.rest

variable [DecidableEq V]

def follow (v : V) : List (Arc V) → Option (V × Bool)
  | [] => some (v,false)
  | e::es =>
    if v = e.src then (follow e.dst es).map (fun r => (r.1,e.mark || r.2)) else none

def join (p : Option (V × Bool)) (q : List (Arc V)) :=
  p.bind fun r => (follow r.1 q).map (fun t => (t.1,r.2 || t.2))

theorem append (p q : List (Arc V)) (v : V) :
    follow v (p++q) = join (follow v p) q := by
  induction p generalizing v with
  | nil => simp [follow,join]
  | cons e p ih =>
    rw [List.cons_append,follow,follow.eq_2 v,ih]
    split
    · cases u : follow e.dst p with
      | none => rfl
      | some t =>
        simp only [join,Option.map_some,Option.bind_some]
        cases follow t.1 q <;> simp [Bool.or_assoc]
    · rfl

def forward (p : Side V) : Option (Tag (V × V)) :=
  (follow p.head.src p.arcs).map (fun r => ((p.head.src,r.1),r.2))

def backward (p : Side V) : Option (Tag (V × V)) :=
  (follow p.head.src p.arcs).map (fun r => ((r.1,p.head.src),r.2))

def closed (p q : Side V) : Bool :=
  match follow p.head.src (p.arcs++q.arcs) with
  | some (v,m) => decide (p.head.src = v) && m
  | none => false

theorem wrong (p : Side V) (v : V) (ne : v ≠ p.head.src) : follow v p.arcs = none := by
  rw [Side.arcs,follow,ite_eq_right ne]

/-- The flattening has a nonzero entry precisely when the ordered pair
of seam vertices agrees and at least one half visits a marked arc. -/
theorem decompose (p q : Side V) :
    closed p q = value (forward p) (backward q) := by
  unfold closed forward backward
  rw [append]
  cases a : follow p.head.src p.arcs with
  | none => cases follow q.head.src q.arcs <;> simp [join,value]
  | some r =>
    obtain ⟨u,b⟩ := r
    simp only [join,Option.bind_some]
    by_cases e : u = q.head.src
    · subst u
      cases follow q.head.src q.arcs with
      | none => simp [value]
      | some w =>
        obtain ⟨t,c⟩ := w
        by_cases h : t = p.head.src
        · subst t; simp [value,entry]
        · simp [value,entry,Ne.symm h]
    · rw [wrong q u e]
      cases follow q.head.src q.arcs <;> simp [value,entry,e]

noncomputable def present {S T : Type} (f : T → Option (Tag S)) (s : S) (i : Bool) : Bool := by
  classical
  exact decide (∃ t, f t = some (s,i))

theorem present_iff {S T : Type} (f : T → Option (Tag S)) (s : S) (i : Bool) :
    present f s i = true ↔ ∃ t, f t = some (s,i) := by simp [present]

variable (p : R → Side V) (q : C → Side V)

noncomputable def flags (s : V × V) : Block :=
  ⟨present (forward ∘ p) s false, present (forward ∘ p) s true,
   present (backward ∘ q) s false, present (backward ∘ q) s true⟩

variable {seams : List (V × V)}
def Includes (p : R → Side V) (seams : List (V × V)) : Prop :=
  ∀ r u, forward (p r) = some u → u.1 ∈ seams

theorem covers (h : Includes p seams) :
    Covers (flags p q) seams (forward ∘ p) (backward ∘ q) := by
  have rows (s : V × V) (i : Bool) :
      (flags p q s).left i = true ↔ ∃ r, (forward ∘ p) r = some (s,i) := by
    cases i <;> exact present_iff _ _ _
  refine ⟨?_,rows,?_⟩
  · rintro s ⟨i,e⟩
    obtain ⟨r,u⟩ := (rows s i).mp e
    exact h r (s,i) u
  · intro s j
    cases j <;> exact present_iff _ _ _

/-- An explicit rank certificate. The basis consists of genuine rows,
    spans by equality, and has trivial kernel over every coefficient field. -/
theorem formula (h : Includes p seams) (n : seams.Nodup) :
    ∃ B : List (Tag (V × V)), B.Nodup ∧ B.length = dimension (flags p q) seams ∧
      (∀ u ∈ B, ∃ r, forward (p r) = some u) ∧
      (∀ r, (∀ c, closed (p r) (q c) = false) ∨
        ∃ u ∈ B, ∀ c, closed (p r) (q c) = value (some u) (backward (q c))) ∧
      (∀ (K : Type) (z : K) (add : K → K → K), (∀ x, add x z = x) →
        ∀ f : Tag (V × V) → K, (∀ c, dot z add f (backward (q c)) B = z) →
        ∀ u ∈ B, f u = z) := by
  have ready := covers p q h
  refine ⟨basis (flags p q) seams, distinct n, cardinal _ _,?_,?_,?_⟩
  · intro u e; exact source ready e
  · intro r
    simp only [decompose]
    exact spans ready r
  · intro K z add right f vanish u e
    exact independent z add f right ready n vanish e

#print axioms Marked.append
#print axioms Marked.decompose
#print axioms Marked.covers
#print axioms Marked.formula
end Marked
