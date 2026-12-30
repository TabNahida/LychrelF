import LanguageMass

namespace DecimalLanguage
open Coded
open DecimalStrip (Gate Cell ten W O cut factor)
set_option maxHeartbeats 1600000
variable {d i j k m n x : Nat} {s t : Gate}

variable {target good : Flags} {out : Prop}

structure Machine (S : Type) where
  step : S → Bool → S
  final : S → Prop
  start : S

namespace Machine

variable {S : Type} (M : Machine S) {q p b r : Nat}

def accepts (s : S) : Lang
  | [] => M.final s
  | c::w => accepts (M.step s c) w

noncomputable def score (b n : Nat) (s : S) := mass b n (M.accepts s)

theorem relation (b n : Nat) (s : S) :
    M.score b (n+1) s=M.score b n (M.step s false)+b*M.score b n (M.step s true) := by
  simp only [score,mass,accepts]

theorem same (h : ∀ w, M.accepts M.start w ↔ Local k w) (b n : Nat) :
    M.score b n M.start=window b k n := by
  exact Nat.le_antisymm (mono b n fun w _ => (h w).mp) (mono b n fun w _ => (h w).mpr)

/-- A single comparison at every state propagates through the whole positive
transfer. This includes states with no continuation and absorbing failure. -/
theorem propagate
    (base : ∀ s, q*M.score b (r+1) s ≤ p*M.score b r s) (e : r≤n) (s : S) :
    q*M.score b (n+1) s ≤ p*M.score b n s := by
  induction e generalizing s with
  | refl => exact base s
  | @step n _ ih =>
    rw [M.relation _ (n+1),M.relation _ n s,Nat.mul_add,Nat.mul_add]
    apply Nat.add_le_add (ih _)
    rw [Nat.mul_left_comm q,Nat.mul_left_comm p]
    exact Nat.mul_le_mul_left _ (ih _)

def Wins (p q j n u v : Nat) := q^n*p^j*u < p^n*q^j*v

theorem onward {u v y : Nat} (pos : 0<p) (a : q*y≤p*u) (e : Wins p q j n u v) :
    Wins p q j (n+1) y v := by
  unfold Wins at *
  rw [Nat.pow_succ,Nat.pow_succ]
  calc
    _ = q^n*p^j*(q*y) := by ac_rfl
    _ ≤ q^n*p^j*(p*u) := Nat.mul_le_mul_left _ a
    _ = p*(q^n*p^j*u) := by ac_rfl
    _ < p*(p^n*q^j*v) := Nat.mul_lt_mul_of_pos_left e pos
    _ = _ := by ac_rfl

/-- The finite inputs concern a regular relaxation. If the maximizing
time lies within its window, its best prefactor is exact for true inputs. -/
theorem peak (pos : 0<p) (short : j≤k) (early : j<r)
    (recognizes : ∀ w, M.accepts M.start w ↔ Local k w)
    (small : ∀ i, i≤r → i≠j →
      Wins p q j i (M.score b i M.start) (M.score b j M.start))
    (base : ∀ s, q*M.score b (r+1) s ≤ p*M.score b r s)
    (n : Nat) (other : n≠j) :
    Wins p q j n (count b n) (count b j) := by
  have upper : count b n ≤ M.score b n M.start := by
    rw [M.same recognizes]
    exact (sandwich _ _ _).1
  have exact_at : count b j = M.score b j M.start := by
    rw [M.same recognizes,(sandwich _ _ _).2 short]
  rw [exact_at]
  suffices Wins p q j n (M.score b n M.start) (M.score b j M.start) from
    Nat.lt_of_le_of_lt (Nat.mul_le_mul_left _ upper) this
  by_cases e : n≤r
  · exact small n e other
  have a : r≤n := by omega
  clear e other upper
  induction a with
  | refl => exact small _ (Nat.le_refl _) (by omega)
  | @step n h ih => exact onward pos (M.propagate base h M.start) ih

end Machine

end DecimalLanguage
