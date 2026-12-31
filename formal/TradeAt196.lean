import TradeBounds
import TradeCore

namespace DecimalTrade
open Guard.Budget (ten highEq lowEq qBound hiBound)
open Middle (pair high low upper lower next)
open DecimalRead
set_option maxHeartbeats 18000000
set_option maxRecDepth 8192
variable {x y i j a b k n r t m u v p : Nat} {z : Bank} {s : Point}

/-- The table needs only a short verified prefix to specialize the
bound to all later times on the 196 orbit. -/
theorem credit196 :
    hits 196 17+2*W (O 196 17)+price bank root (O 196 17)<17+2*W 196 := by
  decide +kernel

theorem prefixBalance :
    hits 196 17=0 ∧ O 196 17=1794102596 ∧ price bank root (O 196 17)=2 := by
  decide +kernel

end DecimalTrade
