import SampleRow

/-! The total over a gap has a perfectly uniform residue when one unused
input pair has distinct digits. At a flat step two half columns have to be
accounted for at the ends. On a growth step they are already inside. -/
namespace DecimalSample

def total (f : Tape) : Nat → Int
  | 0 => 0
  | i+1 => total f i + f i

theorem addCol (f : Tape) (i : Nat) : total f (i+1) = total f i + f i := rfl

def band (f : Tape) (a b : Nat) := total f b - total f a
def gap (x : Row) (a b : Nat) := band x.q (a+1) b
def fee (x y : Row) (e a b : Nat) : Int :=
  if e = 0 then (x.u a : Int)+x.d b else (y.q b : Int)

variable {x y z w : Row} {n a b e i : Nat}

theorem sameBand {f g : Tape} (le : a ≤ b)
    (p : ∀ j, a ≤ j → j < b → f j = g j) : band f a b = band g a b := by
  induction b with
  | zero => unfold band; rw [show a = 0 by omega]; rfl
  | succ b ih =>
    by_cases t : a = b+1
    · simp [band,t]
    have h := ih (by omega) (fun j l u => p j l (by omega))
    have := p b (by omega) (by omega)
    unfold band at *
    rw [total,addCol g (b)]
    omega

theorem Valid.balance (v : Valid x n) (f : i ≤ n) :
    (total x.d i + x.c i - total x.q i - x.c 0) % 9 = 0 ∧
    (total x.u i - x.h i - total x.q i + x.h 0) % 9 = 0 := by
  induction i with
  | zero => simp [total]; omega
  | succ i ih =>
    have p := ih (by omega)
    have := v.low i f
    have := v.high i f
    rw [total,addCol x.u (i),addCol x.q (i)]
    omega

theorem Step.sliding (v : Step x y n e) (f : i+e ≤ n) :
    total y.q (i+e) - total y.q e =
    total x.d (i+e) - total x.d e + total x.u i := by
  induction i with
  | zero => simp [total]
  | succ i ih =>
    have h := ih (by omega)
    have j := v.join i (by omega)
    rw [Nat.succ_add,total,addCol x.d (i+e),addCol x.u (i)]
    omega

theorem Step.halves (v : Step x y n e) (l : a < b) (u : b < n) :
    gap y a b + fee x y e a b =
    band x.d (a+1) (b+1) + band x.u a b := by
  have bit := v.bit
  have p := v.sliding (i:=a) (by omega)
  have q := v.sliding (i:=b) (by omega)
  unfold gap band fee
  by_cases z : e = 0
  · subst e
    simp only [Nat.add_zero] at *
    have j := v.join a (by omega)
    have k := v.join b (by omega)
    simp only [Nat.add_zero] at j k
    rw [total,addCol x.d (b),addCol x.d (a)]
    simp only [ite_true]
    omega
  · have : e = 1 := by omega
    subst e
    rw [addCol y.q (b),addCol x.d (b)] at q
    rw [addCol x.d (b)]
    simp only [ite_eq_right (show (1:Nat) ≠ 0 by decide)]
    omega

theorem flux (v : Step x y n e) (l : a < b) (u : b < n)
    (left : x.q a ≠ 9) (right : x.q b ≠ 9) :
    (gap y a b + fee x y e a b - 2*gap x a b - x.q a - x.q b) % 9 = 0 := by
  rw [v.halves l u]
  have c := (v.toValid.block (i:=a) (by omega) left).1
  have h := (v.toValid.block u right).1
  have s := (v.toValid.balance (i:=a+1) (by omega)).1
  have t := (v.toValid.balance (i:=b+1) (by omega)).1
  have r := (v.toValid.balance (i:=a) (by omega)).2
  have z := (v.toValid.balance (i:=b) (by omega)).2
  rw [addCol x.q (b)] at t
  rw [addCol x.q (a)] at s
  unfold gap band
  rw [addCol x.q (a)]
  omega

end DecimalSample
