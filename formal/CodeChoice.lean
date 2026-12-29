import CodeTour

namespace DecimalCoding
set_option maxHeartbeats 32000000
set_option maxRecDepth 131072

/-- Two 53-step readings differing at exactly the 46th position.
    The first sum is two at every block boundary. -/
def low (b : Bool) : Nat := if b then 5935502848611665 else 5935502848611793
def high (b : Bool) : Nat := if b then 1026665929 else 1026665257

def L0 := [2,0,6,12,9,18,10,13,11,6,9,4]
def L1 := [2,0,6,12,9,18,10,13,14,11,3,8]
def stage (b : Bool) := if b then L1 else L0

theorem full00 : Span cycle L0 L0 (low false) (high false) :=
  inspect_ok (m:=2956054389502025) (by decide +kernel)

theorem full01 : Span cycle L0 L1 (low false) (high false) :=
  inspect_ok (m:=2956054895882401) (by decide +kernel)

theorem full10 : Span cycle L1 L0 (low true) (high true) :=
  inspect_ok (m:=2252946197733769) (by decide +kernel)

theorem full11 : Span cycle L1 L1 (low true) (high true) :=
  inspect_ok (m:=2252946192994609) (by decide +kernel)

theorem arbitrary (s : Nat → Bool) :
    Forever (stage (s 0)) (fun i => low (s i)) (fun i => high (s i)) := by
  refine ⟨fun i => stage (s i), rfl, fun i => ?_⟩
  change Span cycle (stage (s i)) (stage (s (i+1))) (low (s i)) (high (s i))
  cases (s i) <;> cases (s (i+1))
  · exact full00
  · exact full01
  · exact full10
  · exact full11

def H0 := [2,0,6,12,9,18,1,0,1,9,4,17,0]
def H1 := [2,0,6,12,9,18,1,0,8,0,9,17,6]
def J := [2,0,6,12,9,18,1,0,6,4,0,3,1]

theorem stay0 : Span cycle H0 H0 (low false) (high false) :=
  inspect_ok (m:=2766939298484491) (by decide +kernel)

theorem stay1 : Span cycle H1 H1 (low true) (high true) :=
  inspect_ok (m:=4210197023691008) (by decide +kernel)

theorem enter : Span cycle H1 J (low true) (high true) :=
  inspect_ok (m:=4210196500733964) (by decide +kernel)

theorem leave : Span cycle J H0 (low false) (high false) :=
  inspect_ok (m:=3945120109973771) (by decide +kernel)

def change (a b : Bool) := if b then H1 else if a then J else H0

/-- For any nonincreasing binary record, the preceding letter is enough
    additional memory to realize thirteen columns. -/
theorem switch (a b c : Bool) (e : c=true → b=true) :
    Span cycle (change a b) (change b c) (low b) (high b) := by
  cases a <;> cases b <;> cases c <;> first
    | exact stay0
    | exact stay1
    | exact enter
    | exact leave
    | cases e rfl

theorem falling (s : Nat → Bool) (p : ∀ i, s (i+1)=true → s i=true) :
    Forever (change (s 0) (s 0)) (fun i => low (s i)) (fun i => high (s i)) :=
  ⟨fun i => change (s (i-1)) (s i), rfl, fun i => switch _ _ _ (p i)⟩

theorem separation :
    low false ^^^ low true = 128 ∧ high true-high false=32*21 := by decide +kernel

end DecimalCoding
