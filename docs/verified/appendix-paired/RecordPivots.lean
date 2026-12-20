/-!
A list of signed column differences exhibiting independent rows of a
zero-one matrix over every field. Only a left identity and cancellation
against the right summand are needed. One may append a zero column.
-/
namespace RecordRank

abbrev Pivot := Nat × Nat × Nat
abbrev Matrix := Nat → Nat → Bool

def valid (M : Matrix) : List Pivot → Bool
  | [] => true
  | (r,a,b)::xs =>
    (M r a && !(M r b) && xs.all (fun e => M e.1 a == M e.1 b)) && valid M xs

def dot {K : Type u} (z : K) (add : K → K → K) (c : Nat → K)
    (M : Matrix) (j : Nat) : List Pivot → K
  | [] => z
  | p::xs =>
    if M p.1 j then add (c p.1) (dot z add c M j xs) else dot z add c M j xs

theorem agree {K : Type u} (z : K) (add : K → K → K) (c : Nat → K)
    (M : Matrix) (a b : Nat) (xs : List Pivot)
    (h : ∀ p ∈ xs, M p.1 a = M p.1 b) :
    dot z add c M a xs = dot z add c M b xs := by
  induction xs with
  | nil => rfl
  | cons p xs ih =>
    simp only [dot,h p (List.mem_cons_self ..),
        ih (fun t ht => h t (List.mem_cons_of_mem _ ht))]

theorem independent {K : Type u} {z : K} {add : K → K → K}
    (zero : ∀ a, add z a = a) (cancel : ∀ a b, add a b = b → a = z)
    (c : Nat → K) {M : Matrix} {xs : List Pivot} (v : valid M xs = true)
    (h : ∀ j, dot z add c M j xs = z) :
    ∀ p ∈ xs, c p.1 = z := by
  induction xs with
  | nil => simp
  | cons p xs ih =>
    rcases p with ⟨r,a,b⟩
    simp only [valid,Bool.and_eq_true_iff,Bool.not_eq_true',List.all_eq_true,beq_iff_eq] at v
    have g := agree z add c M a b xs v.1.2
    have ca := h a
    have cb := h b
    simp only [dot,v.1.1.1,v.1.1.2,g,Bool.false_eq_true,↓reduceIte] at ca cb
    have cr := cancel (c r) _ (ca.trans cb.symm)
    have h' : ∀ j, dot z add c M j xs = z := by
      intro j
      simpa [dot,cr,zero] using h j
    intro p hp
    rcases List.mem_cons.mp hp with eq|e
    · rw [eq]; exact cr
    · exact ih v.2 h' _ e

#print axioms RecordRank.independent
end RecordRank
