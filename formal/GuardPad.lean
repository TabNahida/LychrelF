import GuardCopy

/-! Create copies on the first step by matching a palindrome with
zeroes. An additional zero pair isolates the first-step comparison. -/
namespace Guard
open Middle (width low high lower upper next pair)
open Ordinary (rev orbit)
variable {b : Nat} (hb : 1 < b) {n x k : Nat}

structure Padded (n x k : Nat) : Prop where
  pos : 0 < x
  pal : x = rev b x
  room : width hb x + k < width hb n
  data : ∀ j, j < width hb x → pair hb n j = high hb x j
  zeros : ∀ j, width hb x ≤ j → j ≤ width hb x+k → pair hb n j = 0

theorem Padded.bound (p : Padded hb n x k) {i : Nat} (limit : i ≤ width hb x+k) :
    pair hb n i < b := by
  by_cases h : i < width hb x
  · rw [p.data _ h]; exact Middle.small hb _ _
  rw [p.zeros _ (by omega) limit]; omega

theorem Padded.carry (p : Padded hb n x k) {i : Nat} (limit : i ≤ width hb x+k) :
    upper hb n i = 0 := by
  have room := p.room
  by_cases edge : i = width hb x+k
  · exact barrier hb (by omega) (p.zeros _ (by omega) limit)
  have := Padded.carry p (i:=i+1) (by omega)
  have := Padded.bound hb p limit
  have := Middle.high_column hb n i (by omega)
  rcases Middle.hi_bit hb n i with e|e <;> omega
termination_by width hb x+k-i
decreasing_by omega

theorem Padded.out (p : Padded hb n x k) {i : Nat} (limit : i < width hb x+k) :
    low hb (next b n) i = pair hb n i ∧ high hb (next b n) i = pair hb n i := by
  have room := p.room
  have clear (j : Nat) (h : j ≤ width hb x+k) : lower hb n j = 0 := by
    induction j with
    | zero => rfl
    | succ j ih =>
      change (pair hb n j + lower hb n j)/b = 0
      rw [ih (by omega),Nat.add_zero,Nat.div_eq_of_lt (Padded.bound hb p (by omega))]
  have a := Middle.low_column hb n i
  rw [clear i (by omega),clear (i+1) limit,Nat.mul_zero] at a
  have c := Middle.high_column hb n i (by omega)
  rw [Padded.carry hb p limit,Padded.carry hb p (by omega : i ≤ width hb x+k),
    Padded.carry hb p (by omega : 0 ≤ width hb x+k),Nat.mul_zero,Nat.add_zero i] at c
  omega

theorem Padded.copies (p : Padded hb n x k) : Copies hb (next b n) x k := by
  have := p.room
  have := Middle.length_step hb n
  refine ⟨p.pos,by omega,?_,?_⟩
  · intro j limit
    have := Padded.out hb p (i:=j) (by omega)
    have := p.data j limit
    have := (pal_iff hb _).mp p.pal j limit
    omega
  · intro j lo hi
    have := Padded.out hb p hi
    have := p.zeros j lo (by omega)
    unfold pair
    omega

theorem Padded.history (p : Padded hb n x k) (safe : Avoid b x k) :
    (orbit b n 1 = rev b (orbit b n 1) ↔ Clear hb n) ∧
    (∀ i, 2 ≤ i → i ≤ k+1 → orbit b n i ≠ rev b (orbit b n i)) ∧
    (Avoid b n (k+1) ↔ ¬Clear hb n) := by
  have first : orbit b n 1 = rev b (orbit b n 1) ↔ Clear hb n :=
    ordinary_pal hb (n:=n) (Middle.positive hb (by have := p.room; omega))
      (Padded.carry hb p (by omega))
  have rest (i : Nat) (l : 2 ≤ i) (h : i ≤ k+1) :
      orbit b n i ≠ rev b (orbit b n i) := by
    rw [show i = 1+(i-1) by omega,Middle.shift]
    exact Copies.inherits hb (Padded.copies hb p) safe (i-1) (by omega) (by omega)
  refine ⟨first,rest,fun miss hit => miss 1 (by omega) (by omega) (first.mpr hit),?_⟩
  intro bad i l h
  by_cases e : i=1
  · subst i; exact fun hit => bad (first.mp hit)
  exact rest i (by omega) h

#print axioms Guard.Padded.history
end Guard
