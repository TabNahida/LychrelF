import GaugeWords

namespace DecimalRead
open Guard.Budget (ten highEq lowEq qBound hiBound)
open Middle (pair high low upper lower width next)
set_option maxHeartbeats 15000000
set_option maxRecDepth 8192
variable {a b c d g h x y i j k m n p q r s t u v w : Nat}

/-- Index by the ten chronological bits. -/
def language : Nat := 0x17a0000000000000000000000000011f4c00000000040000000400011efc117e5fa00003000e113f4e7c010347fe10a00000000000000000007c00000000000013a000020002017e5ffc010357be11bf4c000000000e0000005c01011ffe11ff5fa00003000e117f5ffc0100440000000000

/-- Two unconstrained inner carries leave two extra words. -/
def loose : Nat := 0x17a0000000000000000000000000011f4c00000000040000000400011efc11ff5fa00003000e113f4e7c010347fe10a00000000000000000007c00000000000013a000020002017e5ffc010357be11bf4c000000000e0000005c01011ffe11ff5fa00003000e117f5ffc0100440000000000

def rough (a b : Nat) := possible mid 4 6 a b

def roughCheck (a b : Nat) : Bool :=
  let z := rough a b
  z &&& loose == z

theorem rough_all : each 18 (fun i => each 19 (roughCheck (i+1))) = true := by decide +kernel

theorem rough_in (p : 0<x) :
    (rough (A x) (B x)).testBit (bits x 10) = true := covers middle p 6

theorem bit_in {m n i : Nat} (s : m &&& n=m) (h : m.testBit i = true) :
    n.testBit i=true := by
  have z := congrArg (fun v : Nat => v.testBit i) s
  change (m &&& n).testBit i = m.testBit i at z
  rwa [Nat.testBit_and,h,Bool.true_and] at z

theorem weak (p : 0<x) : loose.testBit (bits x 10) = true := by
  have u := sumPos p
  have f : A x-1 < 18 := by have : A x < 19 := qBound x 0; omega
  have h := extract (extract rough_all f) (qBound x 1)
  simp only [roughCheck,Nat.sub_add_cancel u,beq_iff_eq] at h
  exact bit_in h (rough_in p)

def suspect (w : Nat) := loose.testBit w && !language.testBit w

theorem only_two : each 1024 (fun w =>
    !suspect w || w==656 || w==663) = true := by decide +kernel

def focus (a b : Nat) := (a == 14 && b == 18) ||
    (a == 15 && (b == 7 || b == 8 || b == 16 || b == 17))

theorem focus_all : each 2 (fun i => each 19 (fun b =>
    !(rough (14+i) b).testBit (656+7*i) || focus (14+i) b)) = true := by decide +kernel

theorem focus_case (p : 0<x) (err : bits x 10=656 ∨ bits x 10=663) :
    focus (A x) (B x)=true := by
  have h := rough_in p
  have z : bits x 10=2*bits x 9+G (O x 9) := extra x 9
  have b : G (O x 9)<2 := hiBound _ _
  have q := read p
  rcases err with e|e
  · rw [show bits x 9=328 by omega] at q
    have t : A x=14 := q.symm.trans (by decide +kernel)
    rw [t,e] at h
    rw [t]
    have v := extract (extract focus_all (show 0<2 by decide)) (show B x <19 from qBound x _)
    change (!(rough 14 (B x)).testBit 656 || focus 14 (B x))=true at v
    simpa [h] using v
  · rw [show bits x 9=331 by omega] at q
    have t : A x=15 := q.symm.trans (by decide +kernel)
    rw [t,e] at h
    rw [t]
    have v := extract (extract focus_all (show 1<2 by decide)) (show B x <19 from qBound x _)
    change (!(rough 15 (B x)).testBit 663 || focus 15 (B x))=true at v
    simpa [h] using v

end DecimalRead
