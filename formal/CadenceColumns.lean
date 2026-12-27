import CadencePrefix

/-! Read the two weighted sums directly from ordinary and growing columns.
A group starts at a growth and ends just before the next one. -/
namespace Cadence
set_option maxHeartbeats 2600000

def digits (f : Nat → Int) : Nat → Int
  | 0 => 0
  | n+1 => 2*digits f n + f n

theorem zeroDigits {f : Nat → Int} {n : Nat} (h : ∀ t, t < n → f t = 0) :
    digits f n = 0 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [digits,ih (fun t k => h t (by omega)),h n (by omega)]
    rfl

theorem rangeDigits {f : Nat → Int} {n : Nat} (h : ∀ t, t < n → 0 ≤ f t ∧ f t ≤ 2) :
    0 ≤ digits f n ∧ digits f n ≤ 2*(2^n-1) := by
  induction n with
  | zero => simp [digits]
  | succ n ih =>
    have := ih (fun t k => h t (by omega))
    have u := h n (by omega)
    rw [digits,Int.pow_succ]
    omega

variable {g d : Nat} {R : Rhythm g} {b : Int}

/-- c and r are the low incoming and high outgoing ordinary carries.
e and f are the corresponding bits at a growth. -/
structure Sheet (R : Rhythm g) where
  e : Nat → Nat → Int
  f : Nat → Nat → Int
  c : Nat → Nat → Nat → Int
  r : Nat → Nat → Nat → Int

namespace Sheet
variable (u : Sheet R)

def K (j i : Nat) :=
  R.a i * (u.e j i + u.f j i) +
    digits (fun t => u.c j i t + u.r (j+1) i t) (R.s i)

def L (j i : Nat) :=
  R.a i * (u.e (j+1) i - u.f j i) +
    digits (fun t => u.c (j+1) i t + u.r j i t) (R.s i) + u.f j (i+1)

def record : Record R where
  K := u.K
  L j i := if j=0 then 1 else u.L j i
  first _ := rfl

end Sheet

def bit (x : Int) := 0 ≤ x ∧ x ≤ 1

/-- The sum q 0 is the growing output, q (s i) is the next growing input.
Only the shifted high digit needs an extra offset z. -/
structure Columns (u : Sheet R) (b : Int) (d : Nat) where
  size : 2 ≤ b
  pos : 0 < d
  z : Nat → Nat → Int
  q : Nat → Nat → Nat → Int
  cycle : ∀ j i, z j (i+g) = z j i
  root : ∀ i, z 0 i = 0 ∧ u.e 0 i = 0 ∧ u.f 0 i = 1
  ordinary : ∀ i t, t < R.s i → u.c 0 i t = 0 ∧ u.r 0 i t = 0
  grow : ∀ j i, j < d →
    bit (u.e j i) ∧ bit (u.e (j+1) i) ∧ bit (u.f j i) ∧
    -1 ≤ z (j+1) i ∧
    q j i 0 = (z (j+1) i + b*u.f j i + u.e j i - b*u.e (j+1) i) + (z j i + u.f j i)
  plain : ∀ j i t, j < d → t < R.s i →
    bit (u.c j i t) ∧ bit (u.c (j+1) i t) ∧ bit (u.r (j+1) i t) ∧
    0 ≤ q j i t + u.c j i t - b*u.c (j+1) i t ∧
    q j i t + u.r (j+1) i t - b*u.r j i t < b ∧
    q j i (t+1) = (q j i t + u.c j i t - b*u.c (j+1) i t) +
      (q j i t + u.r (j+1) i t - b*u.r j i t)
  close : ∀ j i, j < d → q j i (R.s i) = z (j+1) (i+1) + b*u.f j (i+1)

namespace Columns
variable {u : Sheet R} (v : Columns u b d)
include v

theorem first (i : Nat) : u.L 0 i = 1 := by
  have step (t : Nat) (h : t < R.s i) : v.q 0 i t < b ∧ u.c 1 i t = 0 := by
    obtain ⟨a,c,r,lo,hi,_⟩ := v.plain 0 i t v.pos h
    obtain ⟨l,p⟩ := v.ordinary i t h
    rw [p,Int.mul_zero] at hi
    rw [l] at lo
    simp only [bit,Nat.reduceAdd] at c r lo hi
    rcases (show u.c 1 i t = 0 ∨ u.c 1 i t = 1 by omega) with h | h
    · exact ⟨by omega,h⟩
    · rw [h,Int.mul_one] at lo
      omega
  have f : u.e 1 i = 1 := by
    have z := (step 0 (R.gap i)).1
    obtain ⟨_,e,_,w,k⟩ := v.grow 0 i v.pos
    obtain ⟨a,c,r⟩ := v.root i
    rw [a,c,r,Int.mul_one] at k
    simp only [bit,Nat.reduceAdd] at e k w
    by_cases h : u.e 1 i = 0
    · rw [h,Int.mul_zero] at k
      omega
    · omega
  unfold Sheet.L
  have a (t : Nat) (ht : t < R.s i) : u.c 1 i t + u.r 0 i t = 0 := by
    rw [(step t ht).2,(v.ordinary i t ht).2]
    rfl
  simp only [Nat.reduceAdd]
  rw [zeroDigits a, f,(v.root i).2.2,(v.root (i+1)).2.2]
  simp

theorem across (j i n : Nat) (a : j < d) (h : n ≤ R.s i) :
    v.q j i n = 2^n * v.q j i 0 +
      digits (fun t => u.c j i t + u.r (j+1) i t) n -
      b * digits (fun t => u.c (j+1) i t + u.r j i t) n := by
  induction n with
  | zero => simp [digits]
  | succ n ih =>
    rw [(v.plain j i n a h).2.2.2.2.2, digits, digits, Int.pow_succ]
    have p := ih (by omega)
    grind

theorem transport (j i : Nat) (h : j < d) :
    v.z (j+1) (i+1) = R.a i * (v.z (j+1) i + v.z j i) + u.K j i - b*u.record.L j i := by
  have e : u.record.L j i = u.L j i := by
    simp only [Sheet.record]
    split
    · subst j; exact (v.first i).symm
    · rfl
  have s := v.across j i (R.s i) h (Nat.le_refl _)
  rw [v.close j i h, (v.grow j i h).2.2.2.2] at s
  rw [e]
  unfold Sheet.K Sheet.L Rhythm.a
  grind

theorem correction (j i : Nat) (h : j < d) :
    0 ≤ u.K j i ∧ u.K j i ≤ 4*R.a i-2 := by
  obtain ⟨e,_,f,_⟩ := v.grow j i h
  unfold bit at e f
  have p := R.low i
  have lo := Int.mul_nonneg (show 0 ≤ R.a i by omega) (show 0 ≤ u.e j i+u.f j i by omega)
  have hi := Int.mul_le_mul_of_nonneg_left (show u.e j i + u.f j i ≤ 2 by omega)
    (show 0 ≤ R.a i by omega)
  have a (t : Nat) (ht : t < R.s i) :
      0 ≤ u.c j i t + u.r (j+1) i t ∧ u.c j i t + u.r (j+1) i t ≤ 2 := by
    obtain ⟨s,_,r,_⟩ := v.plain j i t h ht
    unfold bit at s r
    omega
  have x := rangeDigits a
  change 0 ≤ _ ∧ _ ≤ 2*(R.a i-1) at x
  unfold Sheet.K
  omega

def read : Readout u.record b d where
  z := v.z
  root i := (v.root i).1
  cycle := v.cycle
  step := v.transport

end Columns
end Cadence
