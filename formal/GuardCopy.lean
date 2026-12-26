import GuardFirst

/-!
Copy a whole reverse-and-add trajectory into both ends of a longer
word. A zero pair adjacent to each copy shields the high carry.
At most one such pair is lost at each addition.
-/
namespace Guard
open Middle (width low high lower upper next pair)
open Ordinary (rev orbit)
variable {b : Nat} (hb : 1 < b) {n x k i : Nat}

structure Copies (n x k : Nat) : Prop where
  pos : 0 < x
  room : width hb x + k ≤ width hb n
  same : Same hb n x (width hb x)
  blank : ∀ j, width hb x ≤ j → j < width hb x+k → pair hb n j = 0

theorem barrier (fit : i < width hb n) (e : pair hb n i = 0) : upper hb n i = 0 := by
  have a := Middle.high_column hb n i fit
  have : upper hb n (i+1) ≤ 1 := Middle.bit_bound hb _ _
  rcases Middle.hi_bit hb n i with z|z <;> omega

theorem low_zero (e : pair hb n i = 0) : lower hb n (i+1) = 0 ∧
    low hb (next b n) i = lower hb n i := by
  have a := Middle.low_column hb n i
  have : lower hb n i ≤ 1 := Middle.bit_bound hb _ _
  rcases Middle.lo_bit hb n (i+1) with z|z <;> omega

theorem Copies.step (s : Copies hb n x (k+1)) :
    Copies hb (next b n) (next b x) k := by
  have room := s.room
  have long : 0 < width hb x := by
    by_cases h : width hb x = 0
    · have := Middle.within hb x; rw [h,Nat.pow_zero] at this
      have := s.pos; omega
    omega
  have pos : 0 < n := Middle.positive hb (by omega)
  have e := s.same
  have stop : upper hb n (width hb x) = upper hb x (width hb x) := by
    rw [barrier hb (by omega) (s.blank _ (by omega) (by omega))]
    simp [upper, Middle.carry]
  have transfer := fun j hj => Same.highCarry hb e (by omega)
    (Nat.le_refl _) stop (j:=j) hj
  have grow := transfer 0 (by omega)
  have limit : upper hb x 0 ≤ 1 := Middle.bit_bound hb _ _
  have ex := (Middle.grows hb x s.pos).1
  have en := (Middle.grows hb n pos).1
  have lo : lower hb n (width hb x) = upper hb x 0 := by
    rw [Same.lowCarry hb e (Nat.le_refl _)]
    simp [upper,lower]
  refine ⟨by have := s.pos; unfold next; omega, by omega, ?_, ?_⟩
  · intro j h
    constructor
    · by_cases lt : j < width hb x
      · exact low_transfer hb e lt
      rw [show j = width hb x by omega,(low_zero hb (s.blank _ (by omega) (by omega))).2,lo]
      have a := (Middle.grows hb x s.pos).2 (by omega)
      rw [mirror hb _ (by omega),show width hb (next b x)-1-0=width hb x by omega] at a
      omega
    · by_cases lt : j < upper hb x 0
      · rw [show j = 0 by omega,(Middle.grows hb n pos).2 (by omega),
          (Middle.grows hb x s.pos).2 (by omega)]
      let d := j - upper hb x 0
      have small : d < width hb x := by unfold d; omega
      have a := Middle.high_column hb n d (by omega)
      have c := Middle.high_column hb x d small
      rw [Same.pairs hb e small,transfer (d+1) small,transfer d (by omega),grow] at a
      rw [show j = d+upper hb x 0 by unfold d; omega]
      omega
  · intro j h l
    have q := low_zero hb (s.blank j (by omega) (by omega))
    have lc : lower hb n j = 0 := by
      by_cases boundary : j = width hb x
      · rw [boundary,lo]; omega
      have z := (low_zero hb (s.blank (j-1) (by omega) (by omega))).1
      rwa [show j-1+1=j by omega] at z
    let d := j-upper hb n 0
    have fit : width hb x ≤ d ∧ d+1 < width hb x+(k+1) := by unfold d; omega
    have a := Middle.high_column hb n d (by omega)
    rw [s.blank _ fit.1 (by omega),barrier hb (by omega) (s.blank (d+1) (by omega) fit.2),
      show d+upper hb n 0 = j by unfold d; omega] at a
    unfold pair
    omega

theorem Copies.follows {t : Nat} (s : Copies hb n x k) (bound : t ≤ k) :
    Copies hb (orbit b n t) (orbit b x t) (k-t) := by
  induction t with
  | zero => exact s
  | succ t ih =>
    have a := ih (by omega)
    rw [show k-t = k-(t+1)+1 by omega] at a
    exact Copies.step hb a

theorem Copies.inherits (s : Copies hb n x k) (safe : Avoid b x k) :
    Avoid b n k := by
  intro t p lt pal
  have a := Copies.follows hb s lt
  apply safe t p lt
  apply (pal_iff hb _).mpr
  intro j h
  have co := a.same j h
  have := a.room
  have := (pal_iff hb _).mp pal j (by omega)
  omega

#print axioms Guard.Copies.inherits
end Guard
