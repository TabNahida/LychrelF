import CodeChoice

namespace DecimalCoding
set_option maxHeartbeats 160000000
set_option maxRecDepth 131072

/-- Starting phase zero, up to five 53-step blocks. -/
def prefixModes (n : Nat) : Modes :=
  (cycle ++ cycle ++ cycle ++ cycle ++ cycle).take n

/-- Carry words read most significant bit first, including every initial zero. -/
def lowBits (n : Nat) (b : Bool) : Nat :=
  if b then 5248738525533459 / 2^(53-n)
  else 5305885243292182 * (2^159 + 2^106 + 2^53 + 1) / 2^(212-n)

def sharedBits (n : Nat) : Nat :=
  3713813237 * (2^96 + 2^64 + 2^32 + 1) / 2^(128-n)

def mixedBits : Nat :=
  (5935502848611665 * (2^212 + 2^53) + 5935502848611793 * (2^159 + 2^106 + 1)) / 4

theorem lowSeven :
    Span (prefixModes 53) [8,3,3,2,0,4,1] [15,9,1,14,5,14,7]
      (lowBits 53 true) 3713813244 :=
  inspect_ok (m:=634848970035467)
    (by decide +kernel)

theorem highSeven :
    Span (prefixModes 51) [8,4,9,5,1,4,5] [1,12,15,15,15,11,1]
      (lowBits 51 true) (sharedBits 30) :=
  inspect_ok (m:=704937974693920)
    (by decide +kernel)

theorem lowThirteen :
    Span (prefixModes 199) [7,5,3,0,1,8,7,3,7,7,2,6,5] [13,2,8,6,6,15,16,1,14,5,17,14,13]
      (lowBits 199 false) 1149369526395194768001503091343842388 :=
  inspect_ok (m:=2075251655612377301190593357641389786098170610019232382976)
    (by decide +kernel)

theorem highThirteen :
    Span (prefixModes 198) [7,5,3,0,1,8,7,3,7,7,2,6,5] [1,11,13,4,6,18,18,8,17,13,6,1,3]
      (lowBits 198 false) (sharedBits 119) :=
  inspect_ok (m:=1037625827806188650595296678820695873955002786369352237056)
    (by decide +kernel)

theorem mixedFourteen :
    Span (prefixModes 263) [2,0,6,3,0,6,1,9,9,9,2,5,4,5] [6,1,5,0,12,16,9,9,3,3,8,7,0,2]
      mixedBits 87339078109636239747935410596253729145710471878 :=
  inspect_ok (m:=4987540179486074229161165126219073223326978390323283205045763798210784899629056)
    (by decide +kernel)

end DecimalCoding
