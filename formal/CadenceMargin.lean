import CadenceEnds

/-! Periods at the two ends persist through any finite number of additions.
The streams are indexed from the outside. A growth shifts the high stream
one place inward but leaves the low stream in place. -/
namespace Cadence
set_option maxHeartbeats 3300000

def From (f : Nat → Int) (k L : Nat) : Prop :=
  ∀ i, k ≤ i → f (i+L) = f i

variable {k L : Nat} {b : Int} {q c : Nat → Int}

def carry (b q c : Int) := if b ≤ q+c then (1:Int) else 0

theorem disagree {x y s : Int} (p : bit x) (r : bit y)
    (h : carry b s x ≠ carry b s y) :
    x ≠ y ∧ carry b s x = x ∧ carry b s y = y := by
  unfold bit at *
  by_cases e : b ≤ s+x <;> by_cases f : b ≤ s+y <;>
    simp only [carry,e,f,ite_true,ite_false] at h ⊢ <;> omega

theorem highPeriodic (period : From q k L) (bits : ∀ j, bit (c j))
    (step : ∀ j, c j = carry b (q j) (c (j+1))) : From c k L := by
  intro i hi
  by_cases ok : c (i+L) = c i
  · exact ok
  have walk (n : Nat) : c (i+n) = c i ∧ c (i+n+L) = c (i+L) := by
    induction n with
    | zero => simp
    | succ n ih =>
      have e := step (i+n)
      have f := step (i+n+L)
      rw [period _ (by omega)] at f
      have h := disagree (b:=b) (s:=q (i+n)) (bits (i+n+L+1)) (bits (i+n+1))
        (by rw [←f,←e,ih.1,ih.2]; exact ok)
      rw [show i+n.succ+L=i+n+L+1 by omega, ←Nat.add_assoc]
      constructor <;> omega
  exact (walk L).1

theorem lowPeriodic (period : From q k L) (bits : ∀ j, bit (c j))
    (step : ∀ j, c (j+1) = carry b (q j) (c j)) : From c (k+L) L := by
  have walk (i n : Nat) (hi : k ≤ i) (bad : c (i+n+L) ≠ c (i+n)) :
      c (i+n) = c i ∧ c (i+n+L) = c (i+L) := by
    induction n with
    | zero => simp
    | succ n ih =>
      have e := step (i+n)
      have f := step (i+n+L)
      rw [period _ (by omega)] at f
      rw [show i+n.succ+L=i+n+L+1 by omega, ←Nat.add_assoc] at bad ⊢
      have h := disagree (b:=b) (s:=q (i+n)) (bits (i+n+L)) (bits (i+n))
        (by rw [←f,←e]; exact bad)
      have x := ih h.1
      constructor <;> omega
  intro i hi
  have a := walk (i-L) L (by omega)
  rw [Nat.sub_add_cancel (by omega : L ≤ i)] at a
  by_cases bad : c (i+L) ≠ c i
  · exact (a bad).2
  · omega

structure Stream (b : Int) (p : Nat) where
  q : Nat → Nat → Int
  c : Nat → Nat → Int
  r : Nat → Nat → Int
  shift : Nat → Nat
  bound : ∀ t, t < p → shift t ≤ 1
  low : ∀ t, t < p → ∀ i, bit (c t i)
  high : ∀ t, t < p → ∀ i, bit (r t i)
  lowRule : ∀ t, t < p → ∀ i, c t (i+1) = carry b (q t i) (c t i)
  highRule : ∀ t, t < p → ∀ i, r t i = carry b (q t i) (r t (i+1))
  add : ∀ t, t < p → ∀ i, q (t+1) (i+shift t) =
    (q t (i+shift t) + c t (i+shift t) - b*c t (i+shift t+1)) +
    (q t i + r t (i+1) - b*r t i)

namespace Stream
variable {p : Nat} (x : Stream b p)

def offset (t i : Nat) := x.q t i - b*x.r t i

theorem persist {t : Nat} (h : t ≤ p) (init : From (x.q 0) k L) :
    From (x.q t) (k+t*(L+1)) L := by
  induction t with
  | zero => simpa using init
  | succ t ih =>
    have w := ih (by omega)
    have a := highPeriodic w (x.high t h) (x.highRule t h)
    have c := lowPeriodic w (x.low t h) (x.lowRule t h)
    intro i hi
    rw [Nat.succ_mul] at hi
    have := x.bound t h
    let j := i-x.shift t
    have m : i = j+x.shift t := by unfold j; omega
    have u : k+t*(L+1) ≤ j := by omega
    rw [m, show j+x.shift t+L=j+L+x.shift t by omega,x.add t h,x.add t h,
        show j+L+x.shift t=j+x.shift t+L by omega,
        show j+x.shift t+L+1=j+x.shift t+1+L by omega,
        show j+L+1=j+1+L by omega,
        w _ (by omega),w _ (by omega),c _ (by omega),c _ (by omega),a _ (by omega),a _ (by omega)]

theorem stable (init : From (x.q 0) k L) (t : Nat) (h : t < p)
    (j : Nat) (hj : k+p*(L+1) ≤ j) :
    x.c t (j+L)=x.c t j ∧ x.r t (j+L)=x.r t j ∧
    x.offset t (j-1+L)=x.offset t (j-1) := by
  have w := x.persist (Nat.le_of_lt h) init
  have a := highPeriodic w (x.high t h) (x.highRule t h)
  have c := lowPeriodic w (x.low t h) (x.lowRule t h)
  have bound := Nat.mul_le_mul_right (L+1) h
  rw [Nat.succ_mul] at bound
  refine ⟨c _ (by omega),a _ (by omega),?_⟩
  unfold offset
  rw [w _ (by omega),a _ (by omega)]

end Stream

/-- It is enough to identify the growing offsets with their corresponding
rows. Neither the intervening fixed words nor the sizes of the middle
regions enter this estimate. -/
theorem Columns.block {g p d : Nat} {R : Rhythm g} {u : Sheet R}
    (v : Columns u b d) (x : Stream b p) (init : From (x.q 0) k L) (pos : 0 < L)
    {s : Nat} (enough : k+p*(L+1) ≤ s) (depth : s+L ≤ d)
    (link : ∀ i, ∃ t, t < p ∧ ∀ j, j < d → v.z (j+1) i = x.offset t j) :
    b ≤ 6*(2^s+2^(s+L)-2)*(2^R.total 0 g-1)^(s+L) := by
  apply v.ceiling (s:=s) (by omega) depth
  intro i
  obtain ⟨t,lt,h⟩ := link i
  have f := (x.stable init t lt s enough).2.2
  have span := Nat.mul_le_mul_right (L+1) lt
  rw [Nat.succ_mul] at span
  have e := h (s-1) (by omega)
  have c := h (s-1+L) (by omega)
  rw [show s-1+1=s by omega] at e
  rw [show s-1+L+1=s+L by omega] at c
  exact e.trans (f.symm.trans c.symm)

end Cadence
