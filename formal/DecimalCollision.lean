import CodeTour

namespace DecimalCoding
open DecimalStrip (Gate Cell O W cut factor ten)
open DecimalSignal (neutral)
open Middle (pair next)
set_option maxHeartbeats 2400000
set_option maxRecDepth 131072
variable {n m x y j i k t w b d q r p h l a u : Nat} {s : Gate}

set_option maxHeartbeats 16000000

def headA := [0,6,0,9,9,11]
def tailA := [7,18,4,15,5,11]
def headB := [8,1,7,6,2,2]
def tailB := [8,9,3,12,7,0]
def twelve := [7,18,4,15,18,16,4,9,1,15,11,2]

theorem startA : Span cycle headA tailA 6027164871113238 626805493 :=
  inspect_ok (m:=2867555028758669) (by decide +kernel)

theorem loopA : Span cycle tailA tailA 5305885243292182 3713813237 :=
  inspect_ok (m:=159077570719949) (by decide +kernel)

theorem startB : Span cycle headB tailB 5301515083666707 626805493 :=
  inspect_ok (m:=2904835738420485) (by decide +kernel)

theorem loopB : Span cycle tailB tailB 5248738525533459 3713813237 :=
  inspect_ok (m:=2410903761887237) (by decide +kernel)

theorem wide : Span cycle twelve twelve 5305885243292182 3713813237 :=
  inspect_ok (m:=2274360203689990) (by decide +kernel)

/-- Distinct low records with the same high bits, with and without a transient. -/
theorem double :
    Forever headA (firstThen 6027164871113238 5305885243292182)
      (firstThen 626805493 3713813237) ∧
    Forever headB (firstThen 5301515083666707 5248738525533459)
      (firstThen 626805493 3713813237) ∧
    Forever tailA (fun _ => 5305885243292182) (fun _ => 3713813237) ∧
    Forever tailB (fun _ => 5248738525533459) (fun _ => 3713813237) ∧
    Forever twelve (fun _ => 5305885243292182) (fun _ => 3713813237) :=
  ⟨transient startA loopA,transient startB loopB,periodic loopA,periodic loopB,periodic wide⟩

theorem primitive : Nat.gcd 3713813237 4294967295=1 ∧
    32*((3713813237:Nat)-626805493)=23*4294967296 := by decide +kernel

end DecimalCoding
