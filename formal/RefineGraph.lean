import RefineColumns

namespace DecimalRead.Refinement
open Guard.Budget (ten hiBound)
open Middle (upper)
set_option maxHeartbeats 2000000

/-- An edge may allow an immediate mark, continuation, both, or neither.
These are independent tests, even at the same vertex and with the same bit. -/
structure Graph where
  depth : Nat → Nat
  step : Nat → Word → Nat → Prop
  mark : Nat → Word → Nat → Prop

def dest (g : Graph) (t : Nat) (q : Word) (h : Nat) :=
  successor q (g.depth t) h (g.depth (t+1))

def word (g : Graph) (x t : Nat) := read (O x t) (g.depth t)
def bit (g : Graph) (x t : Nat) := upper ten (O x t) (g.depth t)

/-- A retained path up to and including the output of addition k+1.
Keep the *actual* incoming high carries, not just some choice of them. -/
def Includes (g : Graph) (x k : Nat) : Prop :=
  (∀ t, t<k → g.step t (word g x t) (bit g x t)) ∧
  g.mark k (word g x k) (bit g x k)

def Sound (g : Graph) (m : Nat) (q : Word) (n : Nat) : Prop :=
  ∀ x, 0<x → read x m = q → ∀ k, k<n →
    O x (k+1) = Ordinary.rev 10 (O x (k+1)) → Includes g x k

def empty : Graph := ⟨fun _ => 0, fun _ _ _ => True, fun _ _ _ => True⟩

theorem initial (m : Nat) (q : Word) (n : Nat) : Sound empty m q n :=
  fun _ _ _ _ _ _ => ⟨fun _ _ => True.intro,True.intro⟩

/-- Put back more of the original word. Project a new branch to the old
one by adding inward-to-outward between the two cuts. -/
def refine (g : Graph) (d : Nat → Nat) : Graph :=
  ⟨d,
    fun t q h => g.step t (trim (g.depth t) q) (carry q (d t) h (g.depth t)),
    fun t q h => aligned q (d t) h ∧
      g.mark t (trim (g.depth t) q) (carry q (d t) h (g.depth t))⟩

/-- Forward graph from the initial sums and backward paths ending in a mark. -/
def reachable (g : Graph) (seed : Word) : Nat → Word → Prop
  | 0, q => seed = q
  | t+1, q => ∃ p h, reachable g seed t p ∧ h<2 ∧ g.step t p h ∧ dest g t p h = q

def live (g : Graph) (t : Nat) (q : Word) : Nat → Prop
  | 0 => ∃ h, h<2 ∧ g.mark t q h
  | r+1 => ∃ h, h<2 ∧ g.step t q h ∧ live g (t+1) (dest g t q h) r

/-- A branch can survive by an immediate mark even if it has no live child. -/
def prune (g : Graph) (seed : Word) (n : Nat) : Graph :=
  ⟨g.depth,
    fun t q h => reachable g seed t q ∧ g.step t q h ∧
      ∃ r, t+1+r<n ∧ live g (t+1) (dest g t q h) r,
    fun t q h => reachable g seed t q ∧ g.mark t q h⟩

variable {g : Graph} {x t n k m : Nat} {q : Word} {d : Nat → Nat}

theorem Sound.refinement (s : Sound g m q n) (e : ∀ t, g.depth t ≤ d t) :
    Sound (refine g d) m q n := by
  intro x hx h k l pal
  obtain ⟨a,b⟩ := s x hx h k l pal
  constructor
  · intro t lt
    simp only [refine,word,bit,shorter _ (e t),project (at_pos hx t) (e t)]
    exact a t lt
  simp only [refine,word,bit,shorter _ (e k),project (at_pos hx k) (e k)]
  exact ⟨marked (at_pos hx k) pal (d k),b⟩

def Shrinking (g : Graph) := ∀ t, g.depth (t+1) ≤ g.depth t

theorem next (a : Shrinking g) (hx : 0<x) (t : Nat) :
    dest g t (word g x t) (bit g x t) = word g x (t+1) :=
  successor_eq (at_pos hx t) (a t)

theorem forward (a : Shrinking g) (hx : 0<x) (e : read x (g.depth 0) = q)
    (v : Includes g x k) (l : t≤k) : reachable g q t (word g x t) := by
  induction t with
  | zero => exact e.symm
  | succ t ih =>
    exact ⟨_,_,ih (by omega),hiBound _ _,v.1 t l,next a hx t⟩

theorem backward (a : Shrinking g) (hx : 0<x) (v : Includes g x k)
    {r : Nat} (h : t+r=k) : live g t (word g x t) r := by
  induction r generalizing t with
  | zero =>
    rw [Nat.add_zero] at h
    subst k
    exact ⟨bit g x t,hiBound _ _,v.2⟩
  | succ r ih =>
    refine ⟨bit g x t,hiBound _ _,v.1 t (by omega),?_⟩
    rw [next a hx]
    exact ih (by omega)

theorem Sound.pruning (s : Sound g m q n) (a : Shrinking g) (r : g.depth 0=m) :
    Sound (prune g q n) m q n := by
  intro x hx h k l pal
  have v := s x hx h k l pal
  have b : read x (g.depth 0)=q := by rw [r,h]
  constructor
  · intro t u
    refine ⟨forward a hx b v (by omega),v.1 t u,k-(t+1),by omega,?_⟩
    change live g (t+1) (dest g t (word g x t) (bit g x t)) _
    rw [next a hx]
    exact backward a hx v (by omega)
  exact ⟨forward a hx b v (by omega),v.2⟩

def pass (g : Graph) (d : Nat → Nat) (q : Word) (n : Nat) :=
  prune (refine g d) q n

theorem Sound.pass_valid (s : Sound g m q n) (start : d 0=m)
    (deep : ∀ t, g.depth t≤d t) (shrink : ∀ t, d (t+1)≤d t) :
    Sound (pass g d q n) m q n :=
  (s.refinement deep).pruning shrink start

theorem exclude (s : Sound g m q n)
    (clear : ∀ k, k<n → ∀ u h, h<2 → ¬g.mark k u h)
    (hx : 0<x) (e : read x m=q) (l : k<n) :
    O x (k+1) ≠ Ordinary.rev 10 (O x (k+1)) := by
  intro p
  exact clear k l _ _ (hiBound _ _) (s x hx e k l p).2

end DecimalRead.Refinement
