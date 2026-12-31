import CopyColumns

namespace DecimalRead
open Guard.Budget (ten highEq lowEq qBound hiBound)
open Middle (pair high low upper lower width next)
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192
variable {a b c d g h x y i j k m n p q r s t u v w : Nat}

/-- Observations use the whole canonical word, even at widths one and two. -/
abbrev T := next 10
abbrev O := Ordinary.orbit 10
abbrev W := width ten
abbrev H (x : Nat) := high ten x 0
abbrev L (x : Nat) := low ten x 0
abbrev A (x : Nat) := pair ten x 0
abbrev B (x : Nat) := pair ten x 1
abbrev C (x : Nat) := pair ten x 2
abbrev G (x : Nat) := upper ten x 0

theorem pos (hx : 0<x) : 0<T x := by unfold T next; omega

theorem at_pos (hx : 0<x) (i : Nat) : 0<O x i := by
  induction i with
  | zero => exact hx
  | succ i ih => exact pos ih

theorem shift (x i j : Nat) : O (O x i) j = O x (i+j) := by
  induction j with
  | zero => rfl
  | succ j ih => exact congrArg T ih

theorem along (x i : Nat) : O (T x) i = O x (i+1) := by
  rw [Nat.add_comm i 1]
  exact shift x 1 i

theorem gain (hx : 0<x) : W (T x)=W x+G x := (Middle.grows ten x hx).1

theorem smallH (x : Nat) : H x < 10 := Middle.small ten _ _
theorem smallL (x : Nat) : L x < 10 := Middle.small ten _ _
theorem headPos (hx : 0 < x) : 0 < H x := Middle.leading ten hx
theorem sumPos (hx : 0 < x) : 0 < A x := Nat.add_pos_right _ (headPos hx)

def up (a h : Nat) := (a+h)/10
def top (a h : Nat) := if up a h = 1 then 1 else (a+h)%10
def one (a h : Nat) := a%10 + top a h
def two (a b h : Nat) :=
  (b+a/10)%10 + if up a (up b h) = 1 then (a+up b h)%10 else (b+h)%10
def three (a b c h : Nat) :=
  (c+(b+a/10)/10)%10 +
    if up a (up b (up c h)) = 1 then (b+up c h)%10 else (c+h)%10

theorem stepL (x : Nat) : L (T x)=A x%10 := (lowEq x 0).2

theorem stepH (hx : 0<x) : H (T x)=top (A x) (upper ten x 1) := by
  have z := highEq x 0 hx
  unfold top up A H T
  rw [←z.1]
  rcases Middle.bit ten (n:=x) (j:=0) with m|m
  · simpa only [m,Nat.zero_add,Nat.zero_ne_one,↓reduceIte] using z.2
  · rw [ite_eq_left m]
    exact (Middle.grows ten x hx).2 m

theorem stepA (hx : 0<x) : A (T x)=one (A x) (upper ten x 1) := by
  change L (T x)+H (T x)=_
  rw [stepL,stepH hx]
  rfl

theorem stepB (hx : 0<x) : B (T x)=two (A x) (B x) (upper ten x 2) := by
  have h := highEq x 0 hx
  have k := highEq x 1 hx
  have b := lowEq x 1
  have z : lower ten x 0 = 0 := rfl
  have a := lowEq x 0
  simp only [z,Nat.add_zero] at a
  rw [a.1] at b
  unfold two A B up
  simp only [←k.1,←h.1,←b.2,←h.2,←k.2]
  rcases Middle.bit ten (n:=x) (j:=0) with e|e <;> simp [e,pair,T]

theorem stepC (hx : 0<x) : C (T x)=three (A x) (B x) (C x) (upper ten x 3) := by
  have h := highEq x 0 hx
  have k := highEq x 1 hx
  have r := highEq x 2 hx
  have b := lowEq x 1
  have c := lowEq x 2
  have z : lower ten x 0 = 0 := rfl
  have a := lowEq x 0
  simp only [z,Nat.add_zero] at a
  rw [a.1] at b
  rw [b.1] at c
  unfold three A B C up
  simp only [←r.1,←k.1,←h.1,←c.2,←k.2,←r.2]
  rcases Middle.bit ten (n:=x) (j:=0) with e|e <;> simp [e,pair,T]

def each : Nat → (Nat → Bool) → Bool
  | 0, _ => true
  | n+1,f => f n && each n f

theorem extract {f : Nat → Bool} (z : each n f = true) (h : i<n) : f i = true := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [each,Bool.and_eq_true] at z
    by_cases e : i=n
    · exact e.symm ▸ z.1
    exact ih z.2 (by omega)

def Same (f : Nat → Nat) (x y n : Nat) := ∀ i, i<n → f (O x i)=f (O y i)

theorem Same.drop {f : Nat → Nat} (a : Same f x y (n+1)) : Same f (T x) (T y) n := by
  intro i hi
  rw [along,along]
  exact a _ (by omega)

def bits : Nat → Nat → Nat
  | _,0 => 0
  | x,n+1 => G x*2^n + bits (T x) n

theorem bounded (x n : Nat) : bits x n < 2^n := by
  induction n generalizing x with
  | zero => exact Nat.zero_lt_one
  | succ n ih =>
    have u := ih (T x)
    have p := Nat.pow_pos (n:=n) (by decide : 0<2)
    rw [bits,Nat.pow_succ]
    rcases Middle.bit ten (n:=x) (j:=0) with h|h <;> simp only [G,h,Nat.zero_mul,Nat.one_mul] <;> omega

theorem bits_eq (h : Same G x y n) : bits x n=bits y n := by
  induction n generalizing x y with
  | zero => rfl
  | succ n ih =>
    have u : G x=G y := h 0 (Nat.succ_pos _)
    rw [bits,bits,u,ih h.drop]

end DecimalRead
