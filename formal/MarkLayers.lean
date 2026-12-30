import MarkCell

namespace DecimalMark
open DecimalStrip (Gate factor O)
set_option maxHeartbeats 1300000
variable {x j t m a b p r q i k u v : Nat} {s z : Gate}
variable {C : Choice} {d V : Nat → Nat} {G H : Arc} {L R : Filter}

abbrev Schedule (x a b : Nat) (d : Nat → Nat) :=
  ∀ t, a≤t → t<b → factor (O x t)=d t

def Link (C : Choice) (G : Arc) (d : Nat → Nat) (m j t i k q r : Nat) (z : Gate) :=
  ∃ s, G t i k s ∧ Legal m j t (d t) s z q r ∧ (t=m → C i q)

theorem linked (pos : 0<x) (w : Schedule x a b d) (pal : Branch x m j (V m) C)
    (h : Tracks G x j a b V) (l : a≤t) (u : t<b) :
    Link C G d m j t (V t) (V (t+1)) (Sum x j t) (Sum x j (t+1)) (Tag x (j+1) t) := by
  refine ⟨_,h t l u,?_,?_⟩
  · rw [←w _ l u]
    exact local_step pos pal.1 _ _
  · intro e; subst t; exact pal.2

/-- Two independent reachability passes. A pass may conservatively
    retain extra sums and need not classify unrealizable vertices. -/
structure Passes (C : Choice) (G : Arc) (d : Nat → Nat) (m j a b : Nat) (L R : Filter) : Prop where
  first : ∀ i q, q≤18 → L a i q
  last : ∀ i q, q≤18 → R b i q
  left : ∀ {t i k q r z}, a≤t → t<b →
    Link C G d m j t i k q r z → L t i q → L (t+1) k r
  right : ∀ {t i k q r z}, a≤t → t<b →
    Link C G d m j t i k q r z → R (t+1) k r → R t i q

theorem forward (pos : 0<x) (w : Schedule x a b d) (pal : Branch x m j (V m) C)
    (h : Tracks G x j a b V) (f : Passes C G d m j a b L R)
    (l : a≤t) (u : t≤b) : L t (V t) (Sum x j t) := by
  induction t with
  | zero =>
    rcases (show a=0 by omega) with rfl
    exact f.first _ _ (bound _ _ _)
  | succ t ih =>
    by_cases e : a=t+1
    · subst a
      exact f.first _ _ (bound _ _ _)
    exact f.left (by omega) (by omega)
      (linked pos w pal h (t:=t) (by omega) (by omega)) (ih (by omega) (by omega))

theorem backward (pos : 0<x) (w : Schedule x a b d) (pal : Branch x m j (V m) C)
    (h : Tracks G x j a b V) (f : Passes C G d m j a b L R)
    (l : a≤t) (u : t≤b) : R t (V t) (Sum x j t) := by
  generalize e : b-t=n
  induction n generalizing t with
  | zero =>
    rcases (show t=b by omega) with rfl
    exact f.last _ _ (bound _ _ _)
  | succ n ih =>
    have g := linked pos w pal h l (show t<b by omega)
    exact f.right l (by omega) g (ih (t:=t+1) (by omega) (by omega) (by omega))

def Number := Nat → Nat → Nat → Nat

/-- The numbering may restart at every layer. It need not be injective
    for an exclusion. Every supported move must be kept. -/
def Covers (C : Choice) (G H : Arc) (d : Nat → Nat) (m j p r : Nat)
    (L R : Filter) (F : Number) :=
  ∀ {t i k q u z}, p≤t → t<r → Link C G d m j t i k q u z →
    L t i q → R t i q → L (t+1) k u → R (t+1) k u →
    H t (F t i q) (F (t+1) k u) z

theorem retain {F : Number} (pos : 0<x) (w : Schedule x a b d) (pal : Branch x m j (V m) C)
    (h : Tracks G x j a b V) (f : Passes C G d m j a b L R)
    (l : a≤p) (u : r≤b) (e : Covers C G H d m j p r L R F) :
    Tracks H x (j+1) p r (fun i => F i (V i) (Sum x j i)) := by
  intro t z y
  exact e z y (linked pos w pal h (by omega) (by omega))
    (forward pos w pal h f (by omega) (by omega))
    (backward pos w pal h f (by omega) (by omega))
    (forward pos w pal h f (by omega) (by omega))
    (backward pos w pal h f (by omega) (by omega))

theorem exclusion (pos : 0<x) (w : Schedule x a b d)
    (h : Marked x m → ∃ V, Tracks G x j a b V ∧ C (V m) (Sum x j m))
    (f : Passes C G d m j a b L R) (l : a≤t) (u : t≤b)
    (none : ∀ i q, L t i q → R t i q → False) :
    ¬Marked x m := by
  intro pal
  obtain ⟨V,h,c⟩ := h pal
  have g : Branch x m j (V m) C := ⟨pal,c⟩
  exact none _ _ (forward pos w g h f l u) (backward pos w g h f l u)

end DecimalMark
