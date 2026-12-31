import GaugeLeading
import GaugeWords

namespace DecimalRead
open Guard.Budget (ten highEq lowEq qBound hiBound)
open Middle (pair high low upper lower width next)
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192
variable {a b c d g h x y i j k m n p q r s t u v w : Nat}

theorem Same.current {f : Nat → Nat} (h : Same f x y (n+1)) : f x=f y :=
  h 0 (Nat.succ_pos _)

theorem Same.take {f : Nat → Nat} (h : Same f x y n) (a : k ≤ n) : Same f x y k :=
  fun i hi => h i (Nat.lt_of_lt_of_le hi a)

theorem sum_growth (hx : 0<x) (hy : 0<y) (h : Same A x y 2) : G x=G y := by
  have e := h.current
  have v : A (T x)=A (T y) := h.drop.current
  rw [stepA hx,stepA hy,e] at v
  rw [G,G,(highEq x 0 hx).1,(highEq y 0 hy).1]
  change (A x+upper ten x 1)/10=(A y+upper ten y 1)/10
  rw [e]
  have a := hiBound x 1
  have b := hiBound y 1
  have u : A y < 19 := qBound y 0
  unfold one top up at v
  split at v <;> split at v <;> omega

theorem last_first (h : Same L x y 2) : H x=H y := by
  have u := h.current
  have v : L (T x)=L (T y) := h.drop.current
  rw [stepL,stepL] at v
  change (L x+H x)%10=(L y+H y)%10 at v
  have a := smallH x
  have b := smallH y
  omega

theorem last_sum (h : Same L x y 2) : A x = A y :=
  by change L x+H x=L y+H y; rw [h.current,last_first h]

theorem last_growth (hx : 0<x) (hy : 0<y) (h : Same L x y 3) : G x=G y := by
  apply sum_growth hx hy
  intro i hi
  have e := last_sum (h.take (by decide))
  have f := last_sum h.drop
  rcases (show i=0 ∨ i=1 by omega) with h|h
  · subst i; exact e
  · subst i; exact f

theorem growth_last (hx : 0<x) (hy : 0<y) (h : Same G x y 9) :
    L (T x) = L (T y) := by
  rw [stepL,stepL,growth_sum hx hy h]

theorem growth_first (hx : 0<x) (hy : 0<y) (h : Same G x y 10) :
    H (T x) = H (T y) := by
  have u := growth_last hx hy (h.take (by decide))
  have v := growth_sum (pos hx) (pos hy) h.drop
  change L (T x) + H (T x) = L (T y) + H (T y) at v
  omega

/-- The time s is the first index required to repeat. No preperiod is hidden. -/
def Repeats (f : Nat → Nat) (x s p : Nat) :=
  ∀ i, s ≤ i → f (O x i) = f (O x (i+p))

theorem Repeats.window {f : Nat → Nat} (h : Repeats f x s p) (hi : s ≤ i) (n : Nat) :
    Same f (O x i) (O x (i+p)) n := by
  intro j _
  rw [shift,shift,show i+p+j=i+j+p by omega]
  exact h _ (by omega)

theorem same_period (hx : 0<x) : Repeats G x s p ↔ Repeats A x s p := by
  constructor
  · intro h i hi
    exact growth_sum (at_pos hx _) (at_pos hx _) (h.window hi 9)
  · intro h i hi
    exact sum_growth (at_pos hx _) (at_pos hx _) (h.window hi 2)

theorem ends_period (hx : 0<x) : Repeats H x s p ↔ Repeats L x s p := by
  constructor
  · intro h i hi
    exact leading_last (at_pos hx _) (at_pos hx _) (h.window hi 10)
  · intro h i hi
    exact last_first (h.window hi 2)

theorem ends_width (hx : 0<x) (h : Repeats L x s p) : Repeats G x s p :=
  fun i hi => last_growth (at_pos hx i) (at_pos hx _) (h.window hi 3)

theorem width_ends (hx : 0<x) (h : Repeats G x s p) : Repeats L x (s+1) p := by
  intro i hi
  cases i with
  | zero => omega
  | succ i =>
    rw [show i.succ + p=i+p+1 by omega]
    exact growth_last (at_pos hx i) (at_pos hx _) (h.window (by omega) 9)

/-- Repetition of the widths' increments gives both end digits from the
very next step. The only extra check for the original onset is the units digit. -/
theorem exact_onset (hx : 0<x) : Repeats L x s p ↔
    Repeats G x s p ∧ L (O x s) = L (O x (s+p)) := by
  constructor
  · exact fun h => ⟨ends_width hx h,h s (Nat.le_refl _)⟩
  · rintro ⟨h,e⟩ i hi
    by_cases k : i=s
    · subst i; exact e
    exact width_ends hx h i (by omega)

theorem eventual (hx : 0<x) (p : Nat) :
    ((∃ s, Repeats G x s p) ↔ ∃ s, Repeats A x s p) ∧
    ((∃ s, Repeats G x s p) ↔ ∃ s, Repeats H x s p) ∧
    ((∃ s, Repeats G x s p) ↔ ∃ s, Repeats L x s p) := by
  have e : (∃ s, Repeats G x s p) ↔ ∃ s, Repeats L x s p := by
    constructor
    · rintro ⟨s,h⟩
      exact ⟨s+1,width_ends hx h⟩
    · rintro ⟨s,h⟩
      exact ⟨s,ends_width hx h⟩
  refine ⟨exists_congr (fun _ => same_period hx),?_,e⟩
  exact e.trans (exists_congr (fun _ => (ends_period hx).symm))

end DecimalRead
