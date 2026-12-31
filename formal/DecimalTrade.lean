import TradeAt196
import TradeVerified

namespace DecimalTrade
open Guard.Budget (ten highEq lowEq qBound hiBound)
open Middle (pair high low upper lower next)
open DecimalRead
set_option maxHeartbeats 2200000
set_option maxRecDepth 8192
variable {x y i j a b k n r t m u v p : Nat} {z : Bank} {s : Point}

/-- A single inequality for both growth and visits. No hypothesis
about periodicity, input width, or an external computation. -/
theorem universal (hx : 0<x) (n : Nat) :
    hits x n+2*gains x n≤n+5 ∧ incl x n+2*gains x n≤n+6 :=
  combined certified hx n

theorem decimal196 (n : Nat) :
    hits 196 n+2*gains 196 n≤n+1 ∧
    (hits 196 n+2*gains 196 n=n+1 ↔ n=9) ∧
    (hits 196 n+2*gains 196 n=n ↔ n=0 ∨ n=2 ∨ n=4 ∨ n=8 ∨ n=10) :=
  for196 certified credit196 n

theorem later196 (hn : 11≤n) : hits 196 n+2*gains 196 n<n := by
  obtain ⟨a,b,c⟩ := decimal196 n
  omega

end DecimalTrade
