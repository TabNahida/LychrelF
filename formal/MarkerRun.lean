import MarkerBudget

/-!
A neutral interval has opposing digit sums b-1. When both adjacent
sums are smaller, its first image contains a band of maximal pairs.
One more large sum anywhere rules out a palindrome at the first step.
-/
namespace Marker
open Middle (width low high upper lower pair next)
open Ordinary (orbit rev)
variable {b : Nat} (hb : 1 < b)

structure Run (n a L : Nat) : Prop where
  fit : a+L+1 < width hb n
  left : pair hb n a < b-1
  right : pair hb n (a+L+1) < b-1
  center : ∀ i, a < i → i ≤ a+L → pair hb n i = b-1

variable {n a L r t : Nat}

theorem Run.to_left (s : Run hb n a L) {j : Nat} (lo : a < j) (hi : j ≤ a+L+1) :
    lower hb n j = 0 := by
  induction j with
  | zero => omega
  | succ j ih =>
    change (pair hb n j+lower hb n j)/b = 0
    apply Nat.div_eq_of_lt
    by_cases edge : j = a
    · subst j
      have : lower hb n a ≤ 1 := Middle.bit_bound hb _ _
      have := s.left
      omega
    have := ih (by omega) (by omega)
    have := s.center j (by omega) (by omega)
    omega

theorem Run.to_right (s : Run hb n a L) {j : Nat} (lo : a < j) (hi : j ≤ a+L+1) :
    upper hb n j = 0 := by
  have q := Middle.high_column hb n j (by have := s.fit; omega)
  by_cases edge : j = a+L+1
  · have : upper hb n (j+1) ≤ 1 := Middle.bit_bound hb _ _
    have : pair hb n j < b-1 := edge.symm ▸ s.right
    rcases Middle.hi_bit hb n j with f|f <;> omega
  have := Run.to_right s (j:=j+1) (by omega) (by omega)
  have := s.center j lo (by omega)
  rcases Middle.hi_bit hb n j with f|f <;> omega
termination_by a+L+1-j
decreasing_by omega

theorem Run.start (s : Run hb n a L) :
    Band hb (next b n) (a+1+upper hb n 0) (a+L) 0 := by
  apply full_band hb (by have := s.fit; have := Middle.length_step hb n; omega)
  intro j p h
  let i := j-upper hb n 0
  have li : a < i := by unfold i; omega
  have ri : i ≤ a+L := by unfold i; omega
  have x := Middle.low_column hb n j
  have y := Middle.high_column hb n i (by have := s.fit; omega)
  rw [Run.to_left hb s (j:=j) (by omega) (by omega),Run.to_left hb s (j:=j+1)
    (by omega) (by omega),Nat.mul_zero,s.center j (by omega) h] at x
  rw [Run.to_right hb s li (by omega),Run.to_right hb s (j:=i+1)
    (by omega) (by omega),Nat.mul_zero,s.center i li ri,
    show i+upper hb n 0 = j by unfold i; omega] at y
  unfold pair
  omega

def Big (n : Nat) := ∃ i, i < width hb n ∧ b ≤ pair hb n i

theorem Run.first (radix : 3 ≤ b) (s : Run hb n a L) (big : Big hb n) (len : 0 < L) :
    next b n ≠ rev b (next b n) := by
  obtain ⟨i,fit,large⟩ := big
  have := s.center (a+1) (by omega) (by omega)
  exact forbid hb radix fit (j:=a+1) (by have := s.fit; omega) large (by omega) (by omega)

theorem Run.cost (radix : 3 ≤ b) (s : Run hb n a L) (pos : 0 < L)
    (rr : 2 ≤ r) (base : 2^(r-1) < b) (need : b = 3 → Big hb n)
    (h : 2*r+2*(t+1)+(r-2)*width hb (orbit b n (t+1)) < r*L+(r-2)*width hb n) :
    orbit b n (t+2) ≠ rev b (orbit b n (t+2)) := by
  have inc : upper hb n 0 ≤ 1 := Middle.bit_bound hb _ _
  have p := Middle.positive hb (n:=n) (by have := s.fit; omega)
  have len := (Middle.grows hb n p).1
  rw [show t+2 = 1+(t+1) by omega,Middle.shift]
  apply Band.last hb radix rr base (Run.start hb s) (by omega)
    (fun eq => Run.first hb radix s (need eq) pos)
  rw [show t+1 = 1+t by omega,Middle.shift] at h
  change 2*r+2*(1+t)+(r-2)*width hb (orbit b (next b n) t) < _ at h
  unfold Budget
  rw [len,Nat.mul_add r (a+1),Nat.mul_add r a 1,Nat.mul_one,
    Nat.mul_add r a L,Nat.mul_add (r-2)]
  rcases Middle.bit hb (n:=n) (j:=0) with z|z <;> rw [z] <;>
    simp only [Nat.mul_one,Nat.mul_zero] <;> omega

theorem basic (radix : 3 ≤ b) (s : Run hb n a L) (big : Big hb n)
    (len : t+2 ≤ L) : Guard.Avoid b n t := by
  intro j hj hi
  match j with
  | 0 => omega
  | 1 => exact Run.first hb radix s big (by omega)
  | i+2 =>
    exact Run.cost hb radix s (by omega) (r:=2) (by decide)
      (by change 2 < b; omega) (fun _ => big) (by omega)

theorem accelerated (radix : 5 ≤ b) (s : Run hb n a L) (big : Big hb n)
    (rr : 2 ≤ r) (base : 2^(r-1) < b) (len : 6*r+(r+2)*t < 2*r*L+8) :
    Guard.Avoid b n t := by
  have lenP : 0 < L := by
    by_cases short : L = 0
    · rw [short,Nat.mul_zero] at len; omega
    omega
  intro j hj hi
  match j with
  | 0 => omega
  | 1 => exact Run.first hb (by omega) s big lenP
  | i+2 =>
    have p := Middle.positive hb (n:=n) (by have := s.fit; omega)
    have d := Maximum.growth hb radix p (i+1)
    have sc := Maximum.rate_max hb n
    have w := Nat.mul_le_mul_left (r-2) (show 2*width hb (orbit b n (i+1)) ≤
      i+4+2*width hb n by omega)
    have u := Nat.mul_le_mul_left (r+2) hi
    apply Run.cost hb (by omega) s lenP rr base (fun _ => big)
    rw [Nat.mul_add,Nat.mul_add,Nat.mul_left_comm (r-2) 2,
      Nat.mul_left_comm (r-2) 2,Nat.mul_comm (r-2) 4] at w
    rw [Nat.mul_add,Nat.mul_comm (r+2) 2] at u
    rw [Nat.mul_assoc 2 r L] at len
    have g : (r+2)*i = (r-2)*i + 4*i := by
      rw [←Nat.add_mul,show r-2+4 = r+2 by omega]
    omega

theorem decimal {n a L t : Nat} (s : Run (b:=10) (by decide) n a L)
    (big : Big (b:=10) (by decide) n) (len : 6*t+16 < 8*L) : Guard.Avoid 10 n t :=
  accelerated (by decide) (by decide) s big (r:=4) (by decide) (by decide) (by omega)

#print axioms Marker.basic
#print axioms Marker.accelerated
#print axioms Marker.decimal
end Marker
