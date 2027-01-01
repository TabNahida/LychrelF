import MiddleDigits
import MarkerHit

/-! A horizontal interval of opposite sums. The two carry functions are
indexed at cuts. Only the digit joining the next row uses the width bit.
There is no assumption on the exterior at either end. -/
namespace DecimalSample

abbrev Tape := Nat → Nat
theorem ten : 1 < 10 := by decide

structure Row where
  q : Tape
  c : Tape
  h : Tape
  d : Tape
  u : Tape

structure Valid (x : Row) (n : Nat) : Prop where
  capacity : ∀ i, i < n → x.q i ≤ 18
  smallL : ∀ i, i < n → x.d i < 10
  smallH : ∀ i, i < n → x.u i < 10
  left : ∀ i, i ≤ n → x.c i ≤ 1
  right : ∀ i, i ≤ n → x.h i ≤ 1
  low : ∀ i, i < n → x.q i + x.c i = 10*x.c (i+1) + x.d i
  high : ∀ i, i < n → x.q i + x.h (i+1) = 10*x.h i + x.u i

structure Step (x y : Row) (n e : Nat) : Prop extends Valid x n where
  bit : e ≤ 1
  join : ∀ i, i+e < n → y.q (i+e) = x.d (i+e) + x.u i

def real (a : Nat) : Row :=
  ⟨Middle.pair ten a, Middle.lower ten a, Middle.upper ten a,
    Middle.low ten (Middle.next 10 a), fun i =>
      Middle.high ten (Middle.next 10 a) (i+Middle.upper ten a 0)⟩

theorem literal (a n : Nat) (bound : n ≤ Middle.width ten a) :
    Step (real a) (real (Middle.next 10 a)) n (Middle.upper ten a 0) := by
  refine ⟨⟨?_,fun _ _ => Middle.small ten _ _,fun _ _ => Middle.small ten _ _,
    fun _ _ => Middle.bit_bound ten _ _,fun _ _ => Middle.bit_bound ten _ _,
    fun i _ => Middle.column ten a i,fun i p => Middle.high_column ten a i (by omega)⟩,
    Middle.bit_bound ten _ _,fun i _ => rfl⟩
  intro i _
  change Middle.low ten a i + Middle.high ten a i ≤ 18
  have : Middle.low ten a i < 10 := Middle.small ten _ _
  have : Middle.high ten a i < 10 := Middle.small ten _ _
  omega

theorem excludes (a n i j : Nat) (bound : n ≤ Middle.width ten a) (f : i < n)
    (g : j < n) (big : 9 < (real a).q i) (nz : (real a).q j ≠ 0)
    (other : (real a).q j ≠ 11) :
    Middle.next 10 a ≠ Ordinary.rev 10 (Middle.next 10 a) :=
  Marker.forbid ten (i:=i) (j:=j) (by decide) (by omega) (by omega)
    big (Nat.pos_of_ne_zero nz) other

variable {x y z w : Row} {n a b e i : Nat}

theorem Valid.block (v : Valid x n) (f : i < n) (s : x.q i ≠ 9) :
    x.c (i+1) = x.h i ∧ (x.c (i+1) = 1 ↔ 9 < x.q i) := by
  have := v.low i f
  have := v.high i f
  have := v.left i (by omega)
  have := v.right (i+1) f
  have := v.smallL i f
  have := v.smallH i f
  have := v.left (i+1) f
  have := v.right i (by omega)
  omega

theorem stopped (v : Valid x n) (r : Valid y n) (f : i < n)
    (s : x.q i ≠ 9) (a : x.q i = y.q i) :
    x.c (i+1) = y.c (i+1) ∧ x.h i = y.h i := by
  have p := v.block f s
  have q := r.block f (by rwa [← a])
  have := v.left (i+1) f
  have := r.left (i+1) f
  omega

def Agree (x y : Row) (a b : Nat) : Prop := ∀ i, a ≤ i → i ≤ b → x.q i = y.q i

theorem low_match (v : Valid x n) (r : Valid y n) (p : Agree x y a b)
    (fit : b < n) (s : x.q a ≠ 9) (l : a ≤ i) (u : i ≤ b) :
    x.c (i+1) = y.c (i+1) ∧ (a < i → x.d i = y.d i) := by
  induction i with
  | zero =>
    have q := p 0 l u
    exact ⟨(stopped v r (by omega) (by rwa [show 0 = a by omega]) q).1,by omega⟩
  | succ i ih =>
    have q := p _ l u
    by_cases t : i+1 = a
    · exact ⟨(stopped v r (by omega) (by rwa [t]) q).1,by omega⟩
    have c := (ih (by omega) (by omega)).1
    have := v.low (i+1) (by omega)
    have := r.low (i+1) (by omega)
    have := v.smallL (i+1) (by omega)
    have := r.smallL (i+1) (by omega)
    omega

theorem high_match (v : Valid x n) (r : Valid y n) (p : Agree x y a b)
    (fit : b < n) (s : x.q b ≠ 9) (l : a ≤ i) (u : i ≤ b) :
    x.h i = y.h i ∧ (i < b → x.u i = y.u i) := by
  suffices ∀ k i, b ≤ i+k → a ≤ i → i ≤ b →
      x.h i = y.h i ∧ (i < b → x.u i = y.u i) from this b i (by omega) l u
  intro k
  induction k with
  | zero =>
    intro j m g f
    have q := p j g f
    exact ⟨(stopped v r (by omega) (by rwa [show j = b by omega]) q).2,by omega⟩
  | succ k ih =>
    intro j m g f
    have q := p j g f
    by_cases t : j = b
    · exact ⟨(stopped v r (by omega) (by rwa [t]) q).2,by omega⟩
    have c := (ih (j+1) (by omega) (by omega) (by omega)).1
    have := v.high j (by omega)
    have := r.high j (by omega)
    have := v.smallH j (by omega)
    have := r.smallH j (by omega)
    omega

theorem inner (v : Step x z n e) (r : Step y w n e) (p : Agree x y a b)
    (fit : b < n) (s : x.q a ≠ 9) (t : x.q b ≠ 9)
    (l : a < i) (u : i < b+e) : z.q i = w.q i := by
  have bit := v.bit
  have dl := (low_match v.toValid r.toValid p fit s (i:=i) (by omega) (by omega)).2 l
  have dh := (high_match v.toValid r.toValid p fit t (i:=i-e) (by omega) (by omega)).2 (by omega)
  have vz := v.join (i-e) (by omega)
  have rw' := r.join (i-e) (by omega)
  rw [Nat.sub_add_cancel (show e ≤ i by omega)] at vz rw'
  omega

end DecimalSample
