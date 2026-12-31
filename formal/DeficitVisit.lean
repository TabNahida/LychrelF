import DeficitShape
import LookPal
import PositiveSteps

namespace DecimalRead.Deficit
open Guard.Budget (ten highEq lowEq qBound hiBound)
open Middle (pair high low upper lower width next)
set_option maxHeartbeats 1600000
set_option maxRecDepth 8192
variable {a b c d g h x y i j k m n p q r s t u v w : Nat}

/-- At a palindrome every pair sum is even, including at small widths. -/
theorem evenCheck :
    each 10 (fun b => each 10 (fun c => stops 11 16 (2*b) (2*c))) = true := by
  decide +kernel

/-- A palindromic output requires a payment among these twelve steps. -/
theorem hitCost (hx : 0<x) (h : Visit x) : 0<run x 12 := by
  by_cases u : run x 12=0
  · have a := twelve hx u
    have c : A (T x)=2*L (T x) := pal_pair h 0
    have g := gate hx
    have m := hiBound x 1
    have e := stepA hx
    rw [stepL] at c
    have b : A (T x)=16 := by
      unfold one top up at e
      split at e <;> omega
    have good : side (A (T x))=true := by rw [b]; decide
    change tax x + run (T x) 11=0 at u
    have no := follows (n:=11) (pos hx) good (by omega)
    have v : B (T x)=2*low ten (T x) 1 := pal_pair h 1
    have w : C (T x)=2*low ten (T x) 2 := pal_pair h 2
    rw [b,v,w] at no
    have z := extract (extract evenCheck
      (show low ten (T x) 1 < 10 from Middle.small ten _ _))
      (show low ten (T x) 2 < 10 from Middle.small ten _ _)
    rw [no] at z
    contradiction
  omega

theorem sharpHit : T 8300=8338 ∧ Visit 8300 ∧ run 8300 11=0 ∧ tax (O 8300 11)=1 := by
  decide +kernel

/-- Every length-twelve free segment has a non-palindromic first output. -/
theorem first_safe (hx : 0<x) (h : run x 12=0) : ¬ Visit x := by
  intro v
  have := hitCost hx v
  omega

theorem clearTail (hx : 0<x) (h : ∀ i, ¬ Visit (O x i)) :
    VanLandingham.Lychrel 10 x ∧ Coded.Lychrel ten (T x) := by
  have a : VanLandingham.Lychrel 10 x := by
    refine ⟨hx,?_⟩
    rintro (_|t) ht
    · omega
    exact h t
  exact ⟨a,(VanLandingham.next_iff ten hx).mp a⟩

/-- In particular this tail implication needs no large finite graph. -/
theorem zeroTail (hx : 0<x) (hp : 0<p) (r : Repeats G x 0 p)
    (w : 2*W (O x p)=2*W x+p) :
    VanLandingham.Lychrel 10 x ∧ Coded.Lychrel ten (T x) := by
  have h := count hx r
  have z (i : Nat) : tax (O x i) = 0 := by
    apply none (x:=O x i) (n:=p) (by rw [rotate hx r i];omega) 0 hp
  apply clearTail hx
  intro i
  apply first_safe (at_pos hx i)
  apply allZero
  intro j _
  rw [shift]
  exact z _

end DecimalRead.Deficit
