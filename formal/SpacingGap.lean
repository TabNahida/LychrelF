import SpacingCheck

namespace DecimalRead.Template.Spacing
open Guard.Budget (ten hiBound qBound)
set_option maxHeartbeats 3000000
set_option maxRecDepth 8192
variable {x i j t n k : Nat} {p : Four} {a b c : Bool}
attribute [local irreducible] tick gainBit safe trail timeOK prior event duration

theorem choose {f : Four → Nat → Bool} (w : branch p f = true) (h : i<2) :
    f (move p i) (p.bit i) = true := by
  simp only [branch,Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq,beq_iff_eq] at w
  have e : i=0 ∨ i=1 := by omega
  rcases e with rfl|rfl
  · exact w.1
  rcases w.2 with s|s
  · rw [←s.1,←s.2]; exact w.1
  exact s

def hit (x t : Nat) := O x (t+1) = Ordinary.rev 10 (O x (t+1))

structure Flags (x t : Nat) (a b c : Bool) : Prop where
  fits : a = true → ∀ j, j<t → G (O x j) = gainBit (tick (idAt x) j) ∧
    (hit x j → event (idAt x) j (read (O x j)) (read (O x (j+1))) = true)
  avoids : b = true → ∀ j, j<t → ¬hit x j
  follows : c = true → ∀ j, j<t → trail (idAt x) (j+1) (read (O x (j+1))) = true

theorem add (w : Flags x t a b c) :
    Flags x (t+1)
      (a && G (O x t) == gainBit (tick (idAt x) t) &&
        (!decide (aligned (read (O x t)) (read (O x (t+1)))) ||
          event (idAt x) t (read (O x t)) (read (O x (t+1)))))
      (b && !decide (aligned (read (O x t)) (read (O x (t+1)))))
      (c && trail (idAt x) (t+1) (read (O x (t+1)))) := by
  have marked : hit x t → aligned (read (O x t)) (read (O x (t+1))) := fun z => align z
  constructor
  · intro f j l
    simp only [Bool.and_eq_true,Bool.or_eq_true,Bool.not_eq_true',decide_eq_false_iff_not,
      beq_iff_eq] at f
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ l) with lt|rfl
    · exact w.fits f.1.1 _ lt
    exact ⟨f.1.2,fun e => f.2.resolve_left (fun h => h (marked e))⟩
  · intro f j l
    simp only [Bool.and_eq_true,Bool.not_eq_true',decide_eq_false_iff_not] at f
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ l) with lt|rfl
    · exact w.avoids f.1 _ lt
    exact fun e => f.2 (marked e)
  intro f j l
  simp only [Bool.and_eq_true] at f
  rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ l) with lt|rfl
  · exact w.follows f.1 _ lt
  exact f.2

structure Gap (x n : Nat) : Prop where
  positive : 0<x
  first : safe (idAt x)
  length : 0<n ∧ n≤12
  last : safe (idAt (O x n))
  missing : ∀ j, 0<j → j<n → ¬safe (idAt (O x j))

structure Forecast (x n : Nat) : Prop where
  last : idAt (O x n) = tick (idAt x) n
  before : prior (idAt x) n (idAt (O x n)) (read (O x (n-1))) = true
  fits : ∀ t, t<n → G (O x t) = gainBit (tick (idAt x) t) ∧
    (hit x t → event (idAt x) t (read (O x t)) (read (O x (t+1))) = true)
  length : ∀ t, t<n → hit x t → duration (idAt x) n = true
  route : ∀ t, t<n → hit x t → ∀ j, j<n →
    trail (idAt x) (j+1) (read (O x (j+1))) = true

theorem trace (g : Gap x n) (u : t<n) (l : n≤t+k)
    (v : Flags x t a b c) (w : scan (idAt x) t (read (O x t)) a b c k = true) :
    Forecast x n := by
  induction k generalizing t a b c with
  | zero => omega
  | succ k ih =>
    rw [scan] at w
    have h := choose w (hiBound (O x t) 4)
    have d := actual (at_pos g.positive t)
    rw [←d.1,←d.2,show T (O x t) = O x (t+1) from rfl] at h
    have f := add v
    by_cases e : n=t+1
    · subst n
      have z : safe (locate (read (O x (t+1)))) := g.last
      simp only [z,↓reduceIte] at h
      rw [Bool.and_eq_true,Bool.and_eq_true,Bool.and_eq_true] at h
      refine ⟨?_,?_,f.fits h.1.1.1,?_,?_⟩
      · exact eq_of_beq h.1.1.2
      · exact h.1.2
      · intro t' j s
        have m := h.2
        rw [Bool.or_eq_true] at m
        have u := m.resolve_left (fun a => f.avoids a t' j s)
        rw [Bool.and_eq_true] at u
        exact u.2
      intro t' j s
      have m := h.2
      rw [Bool.or_eq_true] at m
      have u := m.resolve_left (fun a => f.avoids a t' j s)
      rw [Bool.and_eq_true] at u
      exact f.follows u.1
    have z := g.missing (t+1) (by omega) (by omega)
    unfold idAt at z
    simp only [z,↓reduceIte] at h
    exact ih (by omega) (by omega) f h

theorem forecast (g : Gap x n) : Forecast x n := by
  have s := g.first
  have h : idAt x<125 := by unfold safe at s; omega
  have c := correct h
  simp only [test,s,decide_true,Bool.not_true,Bool.false_or] at c
  let d := if idAt x<8 then (read x).d else 0
  have size : d < if idAt x<8 then 19 else 1 := by
    unfold d; split
    · exact qBound x 3
    decide
  have w : read x = row (idAt x) d := by
    by_cases l : idAt x < 8
    · simpa only [d,l,↓reduceIte] using matched h
    simpa only [d,row,l,↓reduceIte] using matched h
  have k := extract c size
  rw [←w] at k
  have z : Flags x 0 true true true :=
    ⟨fun _ _ j => by omega,fun _ _ j => by omega,fun _ _ j => by omega⟩
  exact trace g g.length.1 (by simpa using g.length.2) z k

end DecimalRead.Template.Spacing
