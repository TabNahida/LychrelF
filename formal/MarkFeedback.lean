import MarkLayers

/-! Soundness of feeding a necessary set of input prefixes back into
    another pass. The time intervals need not be nested across rounds. -/
namespace DecimalMark
set_option maxHeartbeats 1400000
variable {x m j k a b p r : Nat} {G H : Arc} {d : Nat → Nat}
variable {L R : Filter} {F : Number}

abbrev Word := Nat → Nat
abbrev Family := Word → Prop
abbrev Names := Nat → Word
variable {S : Family} {N M : Names}

def Necessary (x m k : Nat) (S : Family) :=
  Marked x m → ∃ w, S w ∧ ∀ u, u<k → w u=Sum x u m

theorem unrestricted (x m : Nat) : Necessary x m 0 (fun _ => True) :=
  fun _ => ⟨fun _ => 0,trivial,fun i h => by omega⟩

def Screen (S : Family) (N : Names) (k j : Nat) : Choice :=
  fun i q => j<k → ∃ w, S w ∧ (∀ u, u<j → w u=N i u) ∧ w j=q

def Stage (x m j a b : Nat) (G : Arc) (N : Names) :=
  Marked x m → ∃ V, Tracks G x j a b V ∧ ∀ u, u<j → N (V m) u=Sum x u m

theorem start (pos : 0<x) (a b m : Nat) (N : Names) : Stage x m 0 a b Start N :=
  fun _ => ⟨_,beginAt pos a b,fun _ h => by omega⟩

theorem screen (h : Necessary x m k S) (y : Marked x m) {i : Nat}
    (u : ∀ z, z<j → N i z=Sum x z m) : Screen S N k j i (Sum x j m) := by
  intro small
  obtain ⟨w,sw,bw⟩ := h y
  refine ⟨w,sw,?_,bw j small⟩
  intro t e
  exact (bw t (by omega)).trans (u t e).symm

def Append (N M : Names) (m j : Nat) (F : Number) (L R : Filter) :=
  ∀ i q, L m i q → R m i q → (∀ u, u<j → M (F m i q) u=N i u) ∧ M (F m i q) j=q

theorem advance (pos : 0<x) (w : Schedule x a b d)
    (h : Stage x m j a b G N) (old : Necessary x m k S)
    (f : Passes (Screen S N k j) G d m j a b L R)
    (l : a≤p) (u : r≤b) (z : p≤m) (v : m<r)
    (e : Covers (Screen S N k j) G H d m j p r L R F)
    (add : Append N M m j F L R) :
    Stage x m (j+1) p r H M := by
  intro pal
  obtain ⟨V,g,c⟩ := h pal
  have branch : Branch x m j (V m) (Screen S N k j) := ⟨pal,screen old pal c⟩
  refine ⟨_,retain pos w branch g f l u e,?_⟩
  have s := add (V m) (Sum x j m)
    (forward pos w branch g f (by omega) (by omega))
    (backward pos w branch g f (by omega) (by omega))
  intro i small
  by_cases ij : i=j
  · subst i
    exact s.2
  exact (s.1 i (by omega)).trans (c i (by omega))

theorem save (h : Stage x m j a b G N) (l : a≤m) (u : m<b) (e : k≤j)
    (saveAll : ∀ i v s, G m i v s → ∃ w, S w ∧ ∀ t, t<k → w t=N i t) :
    Necessary x m k S := by
  intro pal
  obtain ⟨V,g,c⟩ := h pal
  obtain ⟨w,sw,agree⟩ := saveAll _ _ _ (g m l u)
  exact ⟨w,sw,fun t a => (agree t a).trans (c t (by omega))⟩

theorem reject (pos : 0<x) (w : Schedule x a b d)
    (h : Stage x m j a b G N) (old : Necessary x m k S)
    (f : Passes (Screen S N k j) G d m j a b L R)
    (l : a≤m) (u : m<b) (empty : ∀ i q, L m i q → R m i q → False) :
    ¬Marked x m := by
  apply exclusion pos w _ f l (Nat.le_of_lt u) empty
  intro pal
  obtain ⟨V,g,c⟩ := h pal
  exact ⟨V,g,screen old pal c⟩
end DecimalMark
