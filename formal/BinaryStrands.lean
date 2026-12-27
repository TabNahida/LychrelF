import BinaryCost

/-!
Binary targets attaining the universal product bound.  The parameter j
lengthens an inner pair of runs.  A second, independent pair of runs
grows once every four steps after a fixed entrance.
-/
namespace BinaryPeak
open Ordinary PowerBases BinaryOverlap
set_option maxHeartbeats 2200000
set_option maxRecDepth 8192

def ones (j : Nat) := List.replicate j 1
def zeros (j : Nat) := List.replicate j 0

theorem size1 (j : Nat) : (ones j).length = j := by simp [ones]
theorem size0 (j : Nat) : (zeros j).length = j := by simp [zeros]
theorem turn1 (j : Nat) : (ones j).reverse = ones j := by simp [ones]
theorem turn0 (j : Nat) : (zeros j).reverse = zeros j := by simp [zeros]
theorem value1 (j : Nat) : PowerBases.read 2 (ones j) = 2^j-1 :=
  RadixShift.readRun hb _
theorem value0 (j : Nat) : PowerBases.read 2 (zeros j) = 0 := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [show zeros (j+1) = 0::zeros j from List.replicate_succ,PowerBases.read,ih,Nat.zero_mul]

theorem allowed1 (j : Nat) : allowed 2 (ones j) := by
  simp [allowed,ones]
  try grind
theorem allowed0 (j : Nat) : allowed 2 (zeros j) := by
  simp [allowed,zeros]
  try grind
theorem join {x y : List Nat} : allowed 2 (x++y) ↔ allowed 2 x ∧ allowed 2 y := by
  simp [allowed]
  grind
theorem push {d : Nat} {x : List Nat} : allowed 2 (d::x) ↔ d < 2 ∧ allowed 2 x := by
  simp [allowed]
theorem empty : allowed 2 [] := by simp [allowed]

def odd0 (j : Nat) : Frame :=
  ⟨[1,0,1], [0,0,1,1,1] ++ ones j ++ [1,0,1] ++ zeros j ++
    [0,0,0,0,1], [0,0,1], false⟩
def odd1 (j : Nat) : Frame :=
  ⟨[1,0,0], [1,1,1,0,0] ++ zeros j ++ [0,0,1,0] ++ ones j ++
    [1,1,1,0,1], [1,1,0], true⟩
def odd2 (j : Nat) : Frame :=
  ⟨[1,0,0], [0,1,0,0,1] ++ ones j ++ [1,0,1,1,1] ++ zeros j ++
    [0,0,1,0,0], [1,1,1], false⟩
def odd3 (j : Nat) : Frame :=
  ⟨[1,0,1], [1,0,1,1,1] ++ zeros j ++ [0,1,0,1,0,0] ++ ones j ++
    [1,0,1,1,1], [0,0,0], true⟩
def odd4 (j : Nat) : Frame :=
  ⟨[1,1,0], [1,0,1,0,0] ++ ones j ++ [0,1,1,1,1,1] ++ zeros j ++
    [1,0,1,0,0], [1,0,1], false⟩
def odd5 (j : Nat) : Frame :=
  ⟨[1,0], [1,1,1,1,0,1] ++ zeros j ++ [0,0,1,1,1,0,1] ++ ones j ++
    [1,1,0,1,0,0], [0,0], true⟩
def odd6 (j : Nat) : Frame :=
  ⟨[1,1], [0,0,1,0,0,0] ++ ones j ++ [1,1,1,1,0,1,0] ++ zeros j ++
    [1,0,0,0,1,1], [0,1], false⟩
def odd7 (j : Nat) : Frame :=
  ⟨[1,0], [1,1,1,1,0,1] ++ zeros j ++ [0,0,1,0,1,0,0,1] ++ ones j ++
    [1,0,1,0,0,0], [0,0], true⟩
def odd8 (j : Nat) : Frame :=
  ⟨[1,1], [0,0,0,0,1,0] ++ ones j ++ [1,0,1,1,1,1,1,0] ++ zeros j ++
    [0,1,0,1,1,1], [0,1], false⟩

def even0 (j : Nat) : Frame :=
  ⟨[1,0,1], [0,0,1,1,1] ++ ones j ++ [1,1,0,1] ++ zeros j ++
    [0,0,0,0,1], [0,0,1], false⟩
def even1 (j : Nat) : Frame :=
  ⟨[1,0,0], [1,1,1,0,0] ++ zeros j ++ [0,1,0,0,0] ++ ones j ++
    [1,1,1,0,1], [1,1,0], true⟩
def even2 (j : Nat) : Frame :=
  ⟨[1,0,0], [0,1,0,0,1] ++ ones j ++ [1,0,1,0,1,1] ++ zeros j ++
    [0,0,1,0,0], [1,1,1], false⟩
def even3 (j : Nat) : Frame :=
  ⟨[1,0,1], [1,0,1,1,1] ++ zeros j ++ [0,1,0,0,0,0,0] ++ ones j ++
    [1,0,1,1,1], [0,0,0], true⟩
def even4 (j : Nat) : Frame :=
  ⟨[1,1,0], [1,0,1,0,0] ++ ones j ++ [0,1,0,0,0,1,1] ++ zeros j ++
    [1,0,1,0,0], [1,0,1], false⟩
def even5 (j : Nat) : Frame :=
  ⟨[1,0,1], [1,1,1,0,1] ++ zeros j ++ [0,0,0,0,0,1,0,1] ++ ones j ++
    [1,1,0,1,0], [0,0,0], true⟩
def even6 (j : Nat) : Frame :=
  ⟨[1,1,0], [0,1,0,0,0] ++ ones j ++ [1,0,1,0,0,1,1,0] ++ zeros j ++
    [1,0,0,0,1], [1,0,1], false⟩
def even7 (j : Nat) : Frame :=
  ⟨[1,0,1], [1,1,1,0,1] ++ zeros j ++ [0,0,0,0,0,1,0,1,1] ++ ones j ++
    [1,0,1,0,0], [0,0,0], true⟩
def even8 (j : Nat) : Frame :=
  ⟨[1,1,0], [0,0,0,1,0] ++ ones j ++ [1,1,0,1,0,1,1,0,0] ++ zeros j ++
    [0,1,0,1,1], [1,0,1], false⟩
def even9 (j : Nat) : Frame :=
  ⟨[1,0], [1,1,1,1,1,0,1] ++ zeros j ++ [0,0,0,0,1,0,1,1] ++ ones j ++
    [1,1,0,1,0,0,0], [0,0], true⟩
def even10 (j : Nat) : Frame :=
  ⟨[1,1], [0,0,0,1,0,0,0] ++ ones j ++ [1,1,0,1,1,1,0,0] ++ zeros j ++
    [1,0,0,0,1,1,1], [0,1], false⟩
def even11 (j : Nat) : Frame :=
  ⟨[1,0], [1,1,1,1,1,0,1] ++ zeros j ++ [0,0,0,0,1,0,1,1,1] ++ ones j ++
    [1,0,1,0,0,0,0], [0,0], true⟩
def even12 (j : Nat) : Frame :=
  ⟨[1,1], [0,0,0,0,0,1,0] ++ ones j ++ [1,1,1,1,0,1,0,0,0] ++ zeros j ++
    [0,1,0,1,1,1,1], [0,1], false⟩

local macro "check_frame" f:ident : tactic =>
  `(tactic| (unfold $f; simp [Frame.ok,PowerBases.read,join,push,allowed1,allowed0,empty]))

local macro "evaluate_frame" : tactic =>
  `(tactic| (simp only [Frame.num,Frame.calc,Frame.turn,Frame.run,List.reverse_append,
        RadixShift.readAppend,value1,value0,size1,size0,turn1,turn0,List.length_append,Nat.pow_add]
             simp [PowerBases.read,Nat.pow_add]
             apply Int.ofNat_inj.mp
             simp only [Int.natCast_add,Int.natCast_mul,Int.natCast_pow]
             repeat rw [Int.ofNat_sub (by omega)]
             try simp only [Int.natCast_add,Int.natCast_mul,Int.natCast_pow]
             grind -verbose))

theorem forever {f : Frame} (ok : f.ok 2)
    (loop : ∀ k, segment hb (f.num 2 k) 4 (f.num 2 (k+1))) (k : Nat) :
    Coded.Lychrel hb (f.num 2 k) := by
  refine ⟨(actual hb ok k).1,?_⟩
  intro t
  induction t using Nat.strongRecOn generalizing k with
  | ind t ih =>
    by_cases h : t < 4
    · exact fun e => (loop k).2 t h ((palindrome hb _).mpr e)
    rw [show t=4+(t-4) by omega,Coded.iterate_sum,(loop k).1]
    exact ih (t-4) (by omega) (k+1)

theorem oddWay (j : Nat) :
    segment hb ((odd0 j).num 2 0) 5 ((odd5 j).num 2 0) := by
  have pos := Nat.two_pow_pos j
  have t0 : segment hb ((odd0 j).num 2 0) 1 ((odd1 j).num 2 0) := by
    apply one (by check_frame odd0)
    unfold odd0 odd1
    evaluate_frame
  have t1 : segment hb ((odd1 j).num 2 0) 1 ((odd2 j).num 2 0) := by
    apply one (by check_frame odd1)
    unfold odd1 odd2
    evaluate_frame
  have t2 : segment hb ((odd2 j).num 2 0) 1 ((odd3 j).num 2 0) := by
    apply one (by check_frame odd2)
    unfold odd2 odd3
    evaluate_frame
  have t3 : segment hb ((odd3 j).num 2 0) 1 ((odd4 j).num 2 0) := by
    apply one (by check_frame odd3)
    unfold odd3 odd4
    evaluate_frame
  have t4 : segment hb ((odd4 j).num 2 0) 1 ((odd5 j).num 2 0) := by
    apply one (by check_frame odd4)
    unfold odd4 odd5
    evaluate_frame
  exact ((((t0.join t1).join t2).join t3).join t4)

theorem oddRing (j k : Nat) :
    segment hb ((odd5 j).num 2 k) 4 ((odd5 j).num 2 (k+1)) := by
  have pos := Nat.two_pow_pos j
  have pow := Nat.two_pow_pos k
  have t5 : segment hb ((odd5 j).num 2 k) 1 ((odd6 j).num 2 k) := by
    apply one (by check_frame odd5)
    unfold odd5 odd6
    evaluate_frame
  have t6 : segment hb ((odd6 j).num 2 k) 1 ((odd7 j).num 2 k) := by
    apply one (by check_frame odd6)
    unfold odd6 odd7
    evaluate_frame
  have t7 : segment hb ((odd7 j).num 2 k) 1 ((odd8 j).num 2 k) := by
    apply one (by check_frame odd7)
    unfold odd7 odd8
    evaluate_frame
  have t8 : segment hb ((odd8 j).num 2 k) 1 ((odd5 j).num 2 (k+1)) := by
    apply one (by check_frame odd8)
    unfold odd8 odd5
    evaluate_frame
  exact (((t5.join t6).join t7).join t8)

theorem oddSafe (j : Nat) : Coded.Lychrel hb ((odd0 j).num 2 0) :=
  lift_segment (oddWay j) (forever (by check_frame odd5) (oddRing j) 0)

theorem evenWay (j : Nat) :
    segment hb ((even0 j).num 2 0) 9 ((even9 j).num 2 0) := by
  have pos := Nat.two_pow_pos j
  have t0 : segment hb ((even0 j).num 2 0) 1 ((even1 j).num 2 0) := by
    apply one (by check_frame even0)
    unfold even0 even1
    evaluate_frame
  have t1 : segment hb ((even1 j).num 2 0) 1 ((even2 j).num 2 0) := by
    apply one (by check_frame even1)
    unfold even1 even2
    evaluate_frame
  have t2 : segment hb ((even2 j).num 2 0) 1 ((even3 j).num 2 0) := by
    apply one (by check_frame even2)
    unfold even2 even3
    evaluate_frame
  have t3 : segment hb ((even3 j).num 2 0) 1 ((even4 j).num 2 0) := by
    apply one (by check_frame even3)
    unfold even3 even4
    evaluate_frame
  have t4 : segment hb ((even4 j).num 2 0) 1 ((even5 j).num 2 0) := by
    apply one (by check_frame even4)
    unfold even4 even5
    evaluate_frame
  have t5 : segment hb ((even5 j).num 2 0) 1 ((even6 j).num 2 0) := by
    apply one (by check_frame even5)
    unfold even5 even6
    evaluate_frame
  have t6 : segment hb ((even6 j).num 2 0) 1 ((even7 j).num 2 0) := by
    apply one (by check_frame even6)
    unfold even6 even7
    evaluate_frame
  have t7 : segment hb ((even7 j).num 2 0) 1 ((even8 j).num 2 0) := by
    apply one (by check_frame even7)
    unfold even7 even8
    evaluate_frame
  have t8 : segment hb ((even8 j).num 2 0) 1 ((even9 j).num 2 0) := by
    apply one (by check_frame even8)
    unfold even8 even9
    evaluate_frame
  exact ((((((((t0.join t1).join t2).join t3).join t4).join t5).join t6).join t7).join t8)

theorem evenRing (j k : Nat) :
    segment hb ((even9 j).num 2 k) 4 ((even9 j).num 2 (k+1)) := by
  have pos := Nat.two_pow_pos j
  have pow := Nat.two_pow_pos k
  have t9 : segment hb ((even9 j).num 2 k) 1 ((even10 j).num 2 k) := by
    apply one (by check_frame even9)
    unfold even9 even10
    evaluate_frame
  have t10 : segment hb ((even10 j).num 2 k) 1 ((even11 j).num 2 k) := by
    apply one (by check_frame even10)
    unfold even10 even11
    evaluate_frame
  have t11 : segment hb ((even11 j).num 2 k) 1 ((even12 j).num 2 k) := by
    apply one (by check_frame even11)
    unfold even11 even12
    evaluate_frame
  have t12 : segment hb ((even12 j).num 2 k) 1 ((even9 j).num 2 (k+1)) := by
    apply one (by check_frame even12)
    unfold even12 even9
    evaluate_frame
  exact (((t9.join t10).join t11).join t12)

theorem evenSafe (j : Nat) : Coded.Lychrel hb ((even0 j).num 2 0) :=
  lift_segment (evenWay j) (forever (by check_frame even9) (evenRing j) 0)

theorem oddForm (j : Nat) :
    width 2 ((odd0 j).num 2 0) = 13+2*(j+3) ∧
      ((odd0 j).num 2 0) + 96*2^(j+3) = 5376*1*2^(j+3)*2^(j+3) + 9 := by
  constructor
  · rw [(actual hb (f:=odd0 j) (by check_frame odd0) 0).2.2.2]
    simp [odd0,size1,size0]
    omega
  · have pos := Nat.two_pow_pos j
    unfold odd0
    evaluate_frame

theorem evenForm (j : Nat) :
    width 2 ((even0 j).num 2 0) = 14+2*(j+3) ∧
      ((even0 j).num 2 0) + 96*2^(j+3) = 5376*2*2^(j+3)*2^(j+3) + 9 := by
  constructor
  · rw [(actual hb (f:=even0 j) (by check_frame even0) 0).2.2.2]
    simp [even0,size1,size0]
    omega
  · have pos := Nat.two_pow_pos j
    unfold even0
    evaluate_frame

#print axioms oddSafe
#print axioms evenSafe
end BinaryPeak
