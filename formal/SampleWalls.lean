import SampleMass

/-! Two copies of a block, seen against possibly different surroundings.
The ends of the common interval stop incoming carries. Narrowing at each
step preserves the common values and confines any difference on its sides. -/
namespace DecimalSample

structure Solid (x y : Row) (n l r : Nat) : Prop where
  inRange : r < n
  ordered : l ≤ r
  same : Agree x y l r
  lhs : x.q l ≠ 9
  rhs : x.q r ≠ 9

structure Trim (l r l' r' e : Nat) : Prop where
  lo : l < l'
  hi : r' < r+e
  order : l' ≤ r'

variable {x y z w : Row} {n l a b r e i j : Nat}

theorem confined (v : Step x z n e) (u : Step y w n e) (s : Solid x y n l a)
    (k : Trim l a i j e) : Agree z w i j :=
  fun _ p q => inner v u s.same s.inRange s.lhs s.rhs
    (Nat.lt_of_lt_of_le k.lo p) (Nat.lt_of_le_of_lt q k.hi)

theorem sideLow (v : Step x z n e) (u : Step y w n e) (s : Solid x y n l a)
    (p : l < i) (q : i < a+e) :
    band z.q (i+1) (a+e) = band w.q (i+1) (a+e) :=
  sameBand q (fun _ m t => inner v u s.same s.inRange s.lhs s.rhs (by omega) t)

theorem sideHigh (v : Step x z n e) (u : Step y w n e) (s : Solid x y n b r)
    (p : b < j) (q : j < r+e) :
    band z.q (b+1) j = band w.q (b+1) j :=
  sameBand p (fun _ m t => inner v u s.same s.inRange s.lhs s.rhs m (by omega))

theorem trap (v : Step x z n e) (u : Step y w n e)
    (left : Solid x y n l a) (right : Solid x y n b r)
    (order : a < b) (pl : l < i) (ql : i < a+e) (pr : b < j) (qr : j < r+e) :
    gap z i j - gap w i j =
      (gap z a b + fee x z e a b) - (gap w a b + fee y w e a b) := by
  have h := sideLow v u left pl ql
  have k := sideHigh v u right pr qr
  have bit := v.bit
  have rang := right.inRange
  unfold gap band fee at *
  by_cases flat : e = 0
  · subst e
    have low := (low_match v.toValid u.toValid left.same left.inRange
      left.lhs (i:=a) left.ordered (by omega)).2 (by omega)
    have high := (high_match v.toValid u.toValid right.same right.inRange
      right.rhs (i:=b) (by omega) right.ordered).2 (by omega)
    have zx := v.join a (by omega)
    have wy := u.join a (by omega)
    have bz := v.join b (by omega)
    have bw := u.join b (by omega)
    simp only [Nat.add_zero,ite_true] at *
    rw [addCol z.q a,addCol w.q a]
    rw [addCol z.q b,addCol w.q b] at k
    omega
  · have : e = 1 := by omega
    subst e
    simp only [ite_eq_right (show (1:Nat) ≠ 0 by decide)]
    rw [addCol z.q b,addCol w.q b] at k
    omega

theorem transported (v : Step x z n e) (u : Step y w n e)
    (left : Solid x y n l a) (right : Solid x y n b r)
    (order : a < b) (pl : l < i) (ql : i < a+e) (pr : b < j) (qr : j < r+e) :
    (gap z i j - gap w i j - 2*(gap x a b - gap y a b)) % 9 = 0 := by
  have p := left.same a left.ordered (by omega)
  have q := right.same b (by omega) right.ordered
  have r1 := right.ordered
  have r2 := right.inRange
  have A := flux v order (by omega) left.rhs right.lhs
  have B := flux u order (by omega) (by rw [← p]; exact left.rhs)
    (by rw [← q]; exact right.lhs)
  rw [trap v u left right order pl ql pr qr]
  omega

end DecimalSample
