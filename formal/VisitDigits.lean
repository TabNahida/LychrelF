import PalShift

/-! Nine-digit inputs with an arbitrarily long initial interval of
palindromes. The last two interior terms break symmetry. We expand
in n = 2^j - 1 so every digit bound is coefficientwise. -/
namespace Visit
open Ordinary PowerBases
set_option maxHeartbeats 5000000
set_option maxRecDepth 3000
variable {b n : Nat} {w : List Nat}

abbrev val := PowerBases.read

def Good (b : Nat) (w : List Nat) := allowed b w ∧ 0 < w.head?.getD 0

theorem advance (hb : 1<b) (ok : Good b w) :
    orbit b (val b w) 1=val b w+val b w.reverse :=
  congrArg (val b w+·) (PowerCuts.canonical hb ok.1 ok.2).2.2.2

theorem appendZero (b : Nat) (xs : List Nat) :
    val b (xs ++ [0])=b*val b xs := by
  induction xs with
  | nil => simp [val,PowerBases.read]
  | cons a xs ih =>
    change PowerBases.read b _=b*PowerBases.read b _
    unfold val at ih
    simp only [List.cons_append,PowerBases.read,ih,List.length_append,List.length_cons,
      List.length_nil,Nat.zero_add,Nat.pow_succ]
    grind -verbose

theorem zeroOut (b : Nat) (zs : List Nat) :
    0*b^zs.length+PowerBases.read b zs=PowerBases.read b zs := by simp

theorem push {a h d carry out : Nat} {xs ys zs : List Nat}
    (l : xs.length=zs.length) (r : ys.length=zs.length)
    (col : a+h+carry=out*b+d)
    (rest : PowerBases.read b xs + PowerBases.read b ys =
      carry*b^zs.length+PowerBases.read b zs) :
    PowerBases.read b (a::xs) + PowerBases.read b (h::ys) =
      out*b^(zs.length+1)+PowerBases.read b (d::zs) := by
  simp only [PowerBases.read,l,r,Nat.pow_succ]
  have t := congrArg (·*b^zs.length) col
  grind -verbose

def base (n : Nat) :=
  7441 + 30736*n + 47360*n^2 + 32256*n^3 + 8192*n^4

def seed (n : Nat) :=
  [1,
   0,
   928 + 2912*n + 3008*n^2 + 1024*n^3,
   1976 + 6072*n + 6144*n^2 + 2048*n^3,
   3039 + 9248*n + 9280*n^2 + 3072*n^3,
   3984 + 12176*n + 12288*n^2 + 4096*n^3,
   3039 + 9248*n + 9280*n^2 + 3072*n^3,
   1976 + 6072*n + 6144*n^2 + 2048*n^3,
   929 + 2912*n + 3008*n^2 + 1024*n^3]

def first (n : Nat) :=
  [930 + 2912*n + 3008*n^2 + 1024*n^3,
   1976 + 6072*n + 6144*n^2 + 2048*n^3,
   3967 + 12160*n + 12288*n^2 + 4096*n^3,
   5960 + 18248*n + 18432*n^2 + 6144*n^3,
   6078 + 18496*n + 18560*n^2 + 6144*n^3,
   5960 + 18248*n + 18432*n^2 + 6144*n^3,
   3967 + 12160*n + 12288*n^2 + 4096*n^3,
   1976 + 6072*n + 6144*n^2 + 2048*n^3,
   930 + 2912*n + 3008*n^2 + 1024*n^3]

def top (n : Nat) :=
  [930 + 3842*n + 5920*n^2 + 4032*n^3 + 1024*n^4,
   1976 + 8048*n + 12216*n^2 + 8192*n^3 + 2048*n^4,
   3967 + 16127*n + 24448*n^2 + 16384*n^3 + 4096*n^4,
   5960 + 24208*n + 36680*n^2 + 24576*n^3 + 6144*n^4,
   6078 + 24574*n + 37056*n^2 + 24704*n^3 + 6144*n^4,
   5960 + 24208*n + 36680*n^2 + 24576*n^3 + 6144*n^4,
   3967 + 16127*n + 24448*n^2 + 16384*n^3 + 4096*n^4,
   1976 + 8048*n + 12216*n^2 + 8192*n^3 + 2048*n^4,
   930 + 3842*n + 5920*n^2 + 4032*n^3 + 1024*n^4]

def penult (n : Nat) :=
  [1860 + 7684*n + 11840*n^2 + 8064*n^3 + 2048*n^4,
   3953 + 16096*n + 24432*n^2 + 16384*n^3 + 4096*n^4,
   494 + 1518*n + 1536*n^2 + 512*n^3,
   4480 + 17680*n + 26000*n^2 + 16896*n^3 + 4096*n^4,
   4716 + 18412*n + 26752*n^2 + 17152*n^3 + 4096*n^4,
   4480 + 17680*n + 26000*n^2 + 16896*n^3 + 4096*n^4,
   493 + 1518*n + 1536*n^2 + 512*n^3,
   3952 + 16096*n + 24432*n^2 + 16384*n^3 + 4096*n^4,
   1860 + 7684*n + 11840*n^2 + 8064*n^3 + 2048*n^4]

def last (n : Nat) :=
  [3721 + 15368*n + 23680*n^2 + 16128*n^3 + 4096*n^4,
   464 + 1456*n + 1504*n^2 + 512*n^3,
   988 + 3036*n + 3072*n^2 + 1024*n^3,
   1520 + 4624*n + 4640*n^2 + 1536*n^3,
   1992 + 6088*n + 6144*n^2 + 2048*n^3,
   1519 + 4624*n + 4640*n^2 + 1536*n^3,
   988 + 3036*n + 3072*n^2 + 1024*n^3,
   464 + 1456*n + 1504*n^2 + 512*n^3,
   3720 + 15368*n + 23680*n^2 + 16128*n^3 + 4096*n^4]

theorem big (n : Nat) : 1<base n := by unfold base; omega

theorem seedOk (n : Nat) : Good (base n) (seed n) := by
  simp [Good,allowed,base,seed]
  omega

theorem firstOk (n : Nat) : Good (base n) (first n) := by
  simp [Good,allowed,base,first]
  omega

theorem topOk (n : Nat) : Good (base n) (top n) := by
  simp [Good,allowed,base,top]
  omega

theorem penultOk (n : Nat) : Good (base n) (penult n) := by
  simp [Good,allowed,base,penult]
  omega

theorem lastOk (n : Nat) : Good (base n) (last n) := by
  simp [Good,allowed,base,last]
  omega

theorem turn1 (n : Nat) :
    orbit (base n) (val (base n) (seed n)) 1=val (base n) (first n) := by
  rw [advance (big n) (seedOk n)]
  unfold val
  conv => rhs; rw [← zeroOut]
  simp only [seed,first,List.reverse_cons,List.reverse_nil,List.cons_append,List.nil_append]
  refine push (carry:=0) rfl rfl (by unfold base; omega) ?_
  refine push (carry:=0) rfl rfl (by unfold base; omega) ?_
  refine push (carry:=0) rfl rfl (by unfold base; omega) ?_
  refine push (carry:=0) rfl rfl (by unfold base; omega) ?_
  refine push (carry:=0) rfl rfl (by unfold base; omega) ?_
  refine push (carry:=0) rfl rfl (by unfold base; omega) ?_
  refine push (carry:=0) rfl rfl (by unfold base; omega) ?_
  refine push (carry:=0) rfl rfl (by unfold base; omega) ?_
  refine push (carry:=0) rfl rfl (by unfold base; omega) ?_
  simp [PowerBases.read]

theorem turn3 (n : Nat) :
    orbit (base n) (val (base n) (top n)) 1=val (base n) (penult n) := by
  rw [advance (big n) (topOk n)]
  unfold val
  conv => rhs; rw [← zeroOut]
  simp only [top,penult,List.reverse_cons,List.reverse_nil,List.cons_append,List.nil_append]
  refine push (carry:=0) rfl rfl (by unfold base; omega) ?_
  refine push (carry:=1) rfl rfl (by unfold base; omega) ?_
  refine push (carry:=1) rfl rfl (by unfold base; omega) ?_
  refine push (carry:=1) rfl rfl (by unfold base; omega) ?_
  refine push (carry:=1) rfl rfl (by unfold base; omega) ?_
  refine push (carry:=1) rfl rfl (by unfold base; omega) ?_
  refine push (carry:=0) rfl rfl (by unfold base; omega) ?_
  refine push (carry:=0) rfl rfl (by unfold base; omega) ?_
  refine push (carry:=0) rfl rfl (by unfold base; omega) ?_
  simp [PowerBases.read]

theorem turn4 (n : Nat) :
    orbit (base n) (val (base n) (penult n)) 1=val (base n) (last n) := by
  rw [advance (big n) (penultOk n)]
  unfold val
  conv => rhs; rw [← zeroOut]
  simp only [penult,last,List.reverse_cons,List.reverse_nil,List.cons_append,List.nil_append]
  refine push (carry:=1) rfl rfl (by unfold base; omega) ?_
  refine push (carry:=0) rfl rfl (by unfold base; omega) ?_
  refine push (carry:=1) rfl rfl (by unfold base; omega) ?_
  refine push (carry:=1) rfl rfl (by unfold base; omega) ?_
  refine push (carry:=1) rfl rfl (by unfold base; omega) ?_
  refine push (carry:=0) rfl rfl (by unfold base; omega) ?_
  refine push (carry:=1) rfl rfl (by unfold base; omega) ?_
  refine push (carry:=0) rfl rfl (by unfold base; omega) ?_
  refine push (carry:=0) rfl rfl (by unfold base; omega) ?_
  simp [PowerBases.read]

theorem turn5 (n : Nat) :
    orbit (base n) (val (base n) (last n)) 1=base n*val (base n) (seed n) := by
  rw [advance (big n) (lastOk n),← appendZero]
  unfold val
  change _ = 1*(base n)^((seed n).tail ++ [0]).length+PowerBases.read (base n) ((seed n).tail ++ [0])
  simp only [last,seed,List.tail_cons,List.reverse_cons,List.reverse_nil,List.cons_append,List.nil_append]
  refine push (carry:=0) rfl rfl (by unfold base; omega) ?_
  refine push (carry:=0) rfl rfl (by unfold base; omega) ?_
  refine push (carry:=0) rfl rfl (by unfold base; omega) ?_
  refine push (carry:=0) rfl rfl (by unfold base; omega) ?_
  refine push (carry:=0) rfl rfl (by unfold base; omega) ?_
  refine push (carry:=0) rfl rfl (by unfold base; omega) ?_
  refine push (carry:=0) rfl rfl (by unfold base; omega) ?_
  refine push (carry:=1) rfl rfl (by unfold base; omega) ?_
  refine push (carry:=0) rfl rfl (by unfold base; omega) ?_
  simp [PowerBases.read]

end Visit
