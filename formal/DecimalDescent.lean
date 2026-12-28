import DecimalTightExamples

/-!
The neutral-pair arithmetic and the width estimate used to check the
decimal score tables. The finite graph and its scores are checked separately.
-/
namespace DecimalLifetime

def image (z b c : Int) := z - 1 + c * (b + 1)

/-- A pair summing to nine multiplies the signed excess by ten.
Here B is 10 to the input width. -/
theorem peel (a d x y B : Int) (pair : a+d = 9) :
    (a*B*10+10*x+d) + (d*B*10+10*y+a) - (100*B-1) =
      10*(x+y-(B-1)) := by
  have := congrArg (· * B) pair
  grind

/-- b is 10 to the output width. The two restored outer digits
are 9c and 9(1-c). -/
theorem restore (z b c : Int) :
    image (10*z) (100*b) c =
      9*c*b*10 + 10*image z b c + 9*(1-c) := by
  unfold image
  grind

theorem swap (z b c : Int) :
    image (-z) b (1-c) = b-1-image z b c := by
  unfold image
  grind

theorem sign (z b c : Int) (bit : c = 0 ∨ c = 1) (range : -b < z ∧ z < b) :
    (0 ≤ image z b c ∧ image z b c < b) ↔
      (c = 0 ∧ 0 < z) ∨ (c = 1 ∧ z < 0) := by
  rcases bit with rfl|rfl <;> simp [image] <;> omega

/-- The actual width may decrease by more than the visible amount d,
even if d is negative. No assumption on the unknown suffix is needed. -/
theorem widthCharge {h m y u d cap : Int} (lower : h ≤ m) (step : y+d ≤ m) :
    max y (min cap (max h u-d)) + d ≤ max m u := by
  omega

structure Estimate (α : Type) where
  price : Int
  nonnegative : 0 ≤ price
  cap : Int
  nonnegCap : 0 ≤ cap
  value : α → Int → Int

namespace Estimate
variable {α : Type} (a : Estimate α)

def Covers (x : α) (m score : Int) : Prop :=
  ∀ u : Int, 0 ≤ u → u ≤ a.cap → score ≤ a.price * max m u + a.value x u

/-- A finite derivation may stop early or use a checked short word.
At a branching point its chosen successor may be any covered continuation. -/
inductive Path : α → Int → Int → Prop
| terminal {x m score} (stop : a.Covers x m score) : Path x m score
| move {x z : α} {m y score cost h d : Int}
    (lower : h ≤ m) (loss : y+d ≤ m) (visible : d ≤ h)
    (localBound : ∀ u : Int, 0 ≤ u → u ≤ a.cap →
      cost - a.price*d + a.value z (min a.cap (max h u-d)) ≤ a.value x u)
    (tail : Path z y score) : Path x m (cost+score)
| weaken {x z : α} {m score : Int}
    (majorant : ∀ u : Int, 0 ≤ u → u ≤ a.cap → a.value z u ≤ a.value x u)
    (tail : Path z m score) : Path x m score

theorem sound {x : α} {m s : Int} (run : a.Path x m s) : a.Covers x m s := by
  induction run with
  | terminal stop => exact stop
  | @move x z m y score cost h d lower loss visible bound tail ih =>
    intro u hu hc
    have wp := widthCharge (u:=u) (cap:=a.cap) lower loss
    have height := Int.mul_le_mul_of_nonneg_left wp a.nonnegative
    rw [Int.mul_add] at height
    have := a.nonnegCap
    have next := ih (min a.cap (max h u-d)) (by omega) (by omega)
    have localStep := bound u hu hc
    omega
  | weaken f tail ih =>
    intro u hu hc
    exact Int.le_trans (ih u hu hc) (Int.add_le_add_left (f u hu hc) _)

end Estimate

theorem minimumGaps {r R m : Int} (width : m ≤ r)
    (small : 44*R ≤ 11*m + 27) (large : 44*R ≤ 11*max m 14 - 23) :
    4*R ≤ r+2 ∧ (3 ≤ R → 4*R+3 ≤ r) := by omega

theorem deviations {r R m D : Int} (width : m ≤ r) (rounds : 3 ≤ R)
    (large : 44*R ≤ 11*max m 14 - 23)
    (weighted : 44*R + 11*D ≤ 11*max m 14 + 32) :
    4*R+D ≤ r+2 := by omega

#print axioms peel
#print axioms restore
#print axioms swap
#print axioms sign
#print axioms Estimate.sound
#print axioms minimumGaps
#print axioms deviations
end DecimalLifetime
