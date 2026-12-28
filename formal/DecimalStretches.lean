import ColumnTape

/-!
For a positive decimal integer each column of reverse-and-add has a sum
between 0 and 18 before carries. At either extreme the two digits are fixed.
All other sums admit at least two splits, away from the leading position.
-/
namespace DecimalRoots
open Middle (low high pair upper lower)

theorem ten : 1 < 10 := by decide
abbrev W := Middle.width ten
abbrev T := Middle.next 10
abbrev Q := pair ten
abbrev L := low ten
abbrev H := high ten
abbrev E (x : Nat) := upper ten x 0

theorem wl (x i : Nat) : L x i ≤ 9 := by
  have : L x i < 10 := Middle.small ten _ _
  omega

theorem wh (x i : Nat) : H x i ≤ 9 := by
  have : H x i < 10 := Middle.small ten _ _
  omega

theorem total (x i : Nat) : Q x i = L x i + H x i := rfl

theorem qb (x i : Nat) : Q x i ≤ 18 := by
  rw [total]
  have := wl x i
  have := wh x i
  omega

theorem lb (x i : Nat) : lower ten x i ≤ 1 := Middle.bit_bound ten _ _
theorem ub (x i : Nat) : upper ten x i ≤ 1 := Middle.bit_bound ten _ _
theorem eb (x : Nat) : E x ≤ 1 := ub x 0

theorem plus (x : Nat) (p : 0 < x) : W (T x) = W x + E x :=
  (Middle.grows ten x p).1

theorem lo (x i : Nat) :
    Q x i + lower ten x i = 10*lower ten x (i+1) + L (T x) i :=
  Middle.column ten x i

theorem hi (x i : Nat) (v : i < W x) :
    Q x i + upper ten x (i+1) = 10*upper ten x i + H (T x) (i+E x) :=
  Middle.high_column ten x i v

def Active (v : Nat) := 0 < v ∧ v < 18
def Fixed (v : Nat) := v = 0 ∨ v = 18

def kind (q : Nat) := if q = 0 then 0 else if q = 18 then 18 else 1

theorem kind_eq {a b : Nat} (z : a = 0 ↔ b = 0) (u : a = 18 ↔ b = 18) :
    kind a = kind b := by simp only [kind,z,u]

-- With growth, a fixed output receives one digit from each of two
-- adjacent input columns. If either input is extreme both are the same.
theorem shifted {x i : Nat} (v : i+1 < W x) (e : E x = 1)
    (f : Fixed (Q (T x) (i+1))) : kind (Q x i) = kind (Q x (i+1)) := by
  have a := lo x i
  have b := lo x (i+1)
  have c := hi x i (by omega)
  have d := hi x (i+1) v
  rw [e] at c d
  have := ub x i
  have := ub x (i+1)
  have := ub x (i+1+1)
  have := lb x i
  have := lb x (i+1)
  have := lb x (i+1+1)
  have := wh (T x) (i+1)
  have := wh (T x) (i+1+1)
  have := wl (T x) i
  have := wl (T x) (i+1)
  have := qb x i
  have := qb x (i+1)
  unfold Fixed at f
  rw [total] at f
  apply kind_eq <;> omega

-- Without growth we ask for the *same* extreme at the two outputs.
theorem level {x i : Nat} (v : i+1 < W x) (e : E x = 0)
    (f : Fixed (Q (T x) i)) (g : Q (T x) i = Q (T x) (i+1)) :
    kind (Q x i) = kind (Q x (i+1)) := by
  have a := lo x i
  have b := lo x (i+1)
  have c := hi x i (by omega)
  have d := hi x (i+1) v
  simp only [e,Nat.add_zero] at c d
  have := ub x i
  have := ub x (i+1)
  have := ub x (i+1+1)
  have := lb x i
  have := lb x (i+1)
  have := lb x (i+1+1)
  have := wh (T x) i
  have := wh (T x) (i+1)
  have := wl (T x) i
  have := wl (T x) (i+1)
  have := qb x i
  have := qb x (i+1)
  unfold Fixed at f
  rw [total] at f
  rw [total,total] at g
  apply kind_eq <;> omega

#print axioms shifted
#print axioms level

end DecimalRoots
