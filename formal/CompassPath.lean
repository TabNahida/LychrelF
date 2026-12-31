import CompassRank

namespace DecimalRead.Compass
open Guard.Budget (ten)
open Middle (pair)
set_option maxHeartbeats 3000000
set_option maxRecDepth 8192
variable {s t x i j k q r u n y m : Nat}

def phase (i : Nat) : Nat → Nat
  | 0 => i
  | n+1 => nextPhase (phase i n)

def follows (i x n : Nat) :=
  0 < x ∧ i < 79 ∧ ∀ t, t < n → G (O x t) = rise (phase i t)

def clock (i x t : Nat) := score 5 (phase i t) (O x t)

theorem root (h : i < 79) :
    nextPhase i < 79 ∧ col i = 0 ∧ prefixAt i = 0 ∧ name i = i ∧
      linked i (nextPhase i) (26+rise i) = true := by
  have z := extract roots h
  simpa only [first,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq,and_assoc] using z

theorem index (hi : i < 79) (t : Nat) : phase i t < 79 := by
  induction t with
  | zero => exact hi
  | succ t ih => exact (root ih).1

theorem edge (f : follows i x n) (ht : t < n) :
    clock i x t < clock i x (t+1) ∨ clock i x t = 18 ∧ clock i x (t+1) = 18 := by
  have h := index f.2.1 t
  have u := root h
  have v := root u.1
  have eq : Back.gate (O x t) (col (phase i t)) = 26+rise (phase i t) := by
    have hb : G (O x t) ≤ 1 := Middle.bit_bound ten _ _
    rw [u.2.1,←f.2.2 t ht]
    unfold Back.gate
    simp only [ite_true]
    split <;> omega
  exact advance_score (n:=5) (at_pos f.1 t) (show phase i t < 815 by omega)
    (show nextPhase (phase i t) < 815 by have := u.1; omega)
    (u.2.1.trans v.2.1.symm) (by rw [eq]; exact u.2.2.2.2) (by omega)

theorem cap (hi : i < 79) (x t : Nat) : clock i x t ≤ 80 := by
  have a := index hi t
  have e : phase i t < 815 := by omega
  exact Nat.le_trans (limits e 5 (O x t)).2 (node e).2.2

theorem read_phase (hi : i < 79) (eq : clock i x t = 18) :
    identify (triple (O x t)) = phase i t := by
  have a := index hi t
  have h := root a
  rw [← h.2.2.2.1]
  exact decoded (show phase i t < 815 by omega)
    (by rw [h.2.1,h.2.2.1]; rfl) (by omega) eq

theorem past (f : follows i x n) (ht : t ≤ n) :
    min t 18 ≤ clock i x t := by
  induction t with
  | zero => omega
  | succ t ih =>
    have := ih (by omega)
    have := edge f (show t < n by omega)
    omega

theorem future (f : follows i x n) (ht : t+k ≤ n) :
    clock i x t + min k 62 ≤ 80 := by
  induction k generalizing t with
  | zero => simpa using cap f.2.1 x t
  | succ k ih =>
    have := ih (t:=t+1) (by omega)
    have := edge f (show t < n by omega)
    omega

/-- A finite interval suffices. The starting integer need not be large. -/
theorem interior (f : follows i x n) (l : 18 ≤ t) (r : t+62 ≤ n) :
    identify (triple (O x t)) = phase i t := by
  apply read_phase f.2.1
  have := past f (show t ≤ n by omega)
  have := future f r
  omega

theorem unique (a : follows i x n) (b : follows j y m)
    (l : 18 ≤ t) (r : t+62 ≤ n) (c : 18 ≤ u) (d : u+62 ≤ m)
    (e : triple (O x t) = triple (O y u)) : phase i t = phase j u := by
  rw [← interior a l r,← interior b c d,e]

/-- Equality of five sums at the two ends of a time interval is enough
to dispense with both margins on a return to the same phase. -/
def agrees (x y : Nat) := ∀ k, k < 5 → pair ten x k = pair ten y k

theorem same_score (h : agrees x y) (hs : s < 815) (k : Nat) :
    score k s x = score k s y := by
  induction k generalizing s with
  | zero => rfl
  | succ k ih =>
    have r := read_ok hs (Guard.Budget.qBound y (col s))
    simp only [score,h _ (node hs).1]
    split <;> rename_i b
    · rfl
    rw [ite_eq_right b] at r
    exact ih r.1

theorem monotone (f : follows i x n) (le : t ≤ u) (hi : u ≤ n) :
    clock i x t ≤ clock i x u := by
  induction u with
  | zero => rw [show t=0 by omega]; exact Nat.le_refl _
  | succ u ih =>
    by_cases eq : t=u+1
    · rw [eq]; exact Nat.le_refl _
    have := ih (by omega) (by omega)
    have := edge f (show u<n by omega)
    omega

theorem closed (f : follows i x n) (pos : 0 < n)
    (loop : phase i n = i) (h : agrees x (O x n)) (ht : t ≤ n) :
    identify (triple (O x t)) = phase i t := by
  have i0 := f.2.1
  have e : clock i x 0 = clock i x n := by
    unfold clock
    rw [loop]
    exact same_score h (show i < 815 by omega) 5
  have z : clock i x 0 < clock i x 1 ∨ clock i x 0 = 18 ∧ clock i x 1 = 18 := edge f pos
  have := monotone f (show 1 ≤ n by omega) (Nat.le_refl _)
  have := monotone f (Nat.zero_le t) ht
  have := monotone f ht (Nat.le_refl _)
  apply read_phase i0
  omega

end DecimalRead.Compass
