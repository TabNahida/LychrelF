import MiddleDigits

/-!
A base-seven window records a finite number of transitions and exterior
digit pairs. Only the two innermost pairs in this window must agree.
-/
namespace Seven

structure Frame where
  W : Nat
  N : Nat
  x : Nat → Nat → Nat
  y : Nat → Nat → Nat
  c : Nat → Nat → Nat
  h : Nat → Nat → Nat
  d : Nat → Nat
  digits : ∀ t, t ≤ N → ∀ j, j ≤ W+1 → x t j < 7 ∧ y t j < 7
  bits : ∀ t j, c t j ≤ 1 ∧ h t j ≤ 1
  first : ∀ t, t ≤ N → c t 0 = 0 ∧ 0 < y t 0
  low : ∀ t, t < N → ∀ j, j ≤ W+1 →
    x t j + y t j + c t j = 7*c t (j+1) + x (t+1) j
  high : ∀ t, t < N → ∀ j, j ≤ W →
    x t j + y t j + h t (j+1) = 7*h t j + y (t+1) (j+h t 0)
  inserted : ∀ t, t < N → h t 0 = 1 → y (t+1) 0 = 1
  middle : ∀ t, t ≤ N → ∀ j, W ≤ j → j ≤ W+1 → x t j = d t ∧ y t j = d t

namespace Frame
variable (r : Frame) (t : Nat)

def bit (t : Nat) := r.h t 0
def q (t : Nat) (j : Nat) := r.x t j + r.y t j
def phase (t : Nat) := 2*r.d t / 7

theorem limit (u : t ≤ r.N) : r.d t < 7 := by
  have := r.middle t u r.W (by omega) (by omega)
  have := r.digits t u r.W (by omega)
  omega

/-- Equal outputs in two consecutive low columns force the same low
carry. The high column is read with the shift caused by growth. -/
theorem steady (u : t < r.N) :
    r.c t r.W = r.h t r.W ∧ r.h t (r.W+1) = r.h t r.W ∧
    r.d (t+1) + 6 * r.c t r.W = 2*r.d t := by
  have a := r.low t u r.W (by omega)
  have b := r.low t u (r.W+1) (by omega)
  have c := r.high t u r.W (by omega)
  have := r.bits t 0
  have := r.bits t r.W
  have := r.bits t (r.W+1)
  have := r.middle t (by omega) r.W (by omega) (by omega)
  have := r.middle t (by omega) (r.W+1) (by omega) (by omega)
  have := r.middle (t+1) u r.W (by omega) (by omega)
  have := r.middle (t+1) u (r.W+1) (by omega) (by omega)
  have := r.middle (t+1) u (r.W+r.h t 0) (by omega) (by omega)
  have same : r.c t r.W = r.c t (r.W+1) := by
    rcases (show r.c t (r.W+1) = 0 ∨ r.c t (r.W+1) = 1 by omega) with h|h <;> omega
  rcases (show r.c t r.W = 0 ∨ r.c t r.W = 1 by omega) with h|h <;> omega

theorem even (u : 0 < t) (v : t ≤ r.N) : r.d t % 2 = 0 := by
  cases t with
  | zero => omega
  | succ i => have := (r.steady i v).2.2; omega

theorem advance (u : 0 < t) (v : t < r.N) :
    r.c t r.W = r.phase t ∧ r.h t r.W = r.phase t ∧
    r.d (t+1) + 6 * r.phase t = 2*r.d t := by
  have a := r.steady t v
  have := r.limit t (by omega)
  have := r.limit (t+1) v
  have := r.even t u (by omega)
  have := r.bits t r.W
  unfold phase
  rcases (show r.d t = 0 ∨ r.d t = 2 ∨ r.d t = 4 ∨ r.d t = 6 by omega)
      with h|h|h|h <;> rw [h] <;> omega

def Alternating := ∀ t, 0 < t → t ≤ r.N → r.d t = 2 ∨ r.d t = 4

theorem cases_digit (n : 0 < r.N) :
    r.Alternating ∨ (∀ t, 0 < t → t ≤ r.N → r.d t = 0) ∨
                    (∀ t, 0 < t → t ≤ r.N → r.d t = 6) := by
  have := r.limit 1 n
  have := r.even 1 (by omega) n
  by_cases z : r.d 1 = 0
  · right; left
    intro t u v
    induction t with
    | zero => omega
    | succ t ih =>
      by_cases h : t = 0
      · subst t; exact z
      have := (r.advance t (by omega) v).2.2
      have := ih (by omega) (by omega)
      omega
  by_cases s : r.d 1 = 6
  · right; right
    intro t u v
    induction t with
    | zero => omega
    | succ t ih =>
      by_cases h : t = 0
      · subst t; exact s
      have a := (r.advance t (by omega) v).2.2
      have := ih (by omega) (by omega)
      unfold phase at a
      omega
  left
  intro t u v
  induction t with
  | zero => omega
  | succ t ih =>
    by_cases h : t = 0
    · subst t; change r.d 1 = 2 ∨ r.d 1 = 4; omega
    have a := (r.advance t (by omega) v).2.2
    have := ih (by omega) (by omega)
    unfold phase at a
    omega

end Frame
end Seven
