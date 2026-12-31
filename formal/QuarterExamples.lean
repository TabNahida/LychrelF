import QuarterPeriod

namespace DecimalRead.Quarter
open Guard.Budget (ten highEq lowEq qBound hiBound)
open Middle (pair high low upper lower width next)
set_option maxHeartbeats 22000000
set_option maxRecDepth 8192
variable {a b c d g h x y i j k m n p q r s t u v w : Nat}

def track (x : Nat) : Nat → List Nat
  | 0 => []
  | n+1 => fee x :: track (T x) n

/-- Boundary witnesses on actual decimal integers. -/
def shows (x l r : Nat) (z : List Nat) :=
  track x (l+z.length+r) = List.replicate l 0 ++ z ++ List.replicate r 0


theorem exampleThree :
    shows 100474 13 9 [3] := by
  unfold shows
  decide +kernel

theorem exampleTriple :
    shows 10019949 13 9 [1,0,0,1,0,0,1] := by
  unfold shows
  decide +kernel

theorem exampleFive :
    shows 1001874 14 9 [2,3] := by
  unfold shows
  decide +kernel

theorem exampleRight :
    shows 10124 9 8 [3,0,0,0,1] := by
  unfold shows
  decide +kernel

theorem exampleLeft :
    shows 10806592960 8 9 [1,0,0,1,0,0,1,0,0,1] := by
  unfold shows
  decide +kernel

end DecimalRead.Quarter
