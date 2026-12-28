import DecimalRiseJoin

/-!
At an odd width, an extremal tree with short parents forces a
particular center parity. For profiles of entirely odd sums this
selects the smaller of the two same-width counts precisely when
the pair count is 1 modulo 3.
-/
namespace DecimalAncestor.Rise
set_option maxHeartbeats 1200000

theorem nextFull (i : Nat) : full (i+1)=(full i).turn true := by
  have app (j : Nat) : List.replicate (j+1) true = List.replicate j true ++ [true] := by
    induction j with
    | zero => rfl
    | succ j ih => exact congrArg (List.cons true) ih
  unfold full score
  rw [app i,List.foldl_append]; rfl

def selected (s : Four) (k : Nat) :=
  if k%2=0 then s.fromOne else s.fromZero
def other (s : Four) (k : Nat) :=
  if k%2=0 then s.fromZero else s.fromOne

theorem swapThree (k : Nat) :
    other (full (k+3+1)) (k+3)+selected (full (k+1)) k =
    selected (full (k+3+1)) (k+3)+other (full (k+1)) k := by
  rw [show k+3+1=k+1+3 by omega, nextFull (k+1+2),nextFull (k+1+1),nextFull (k+1)]
  by_cases h : k%2=0
  · have j : (k+3)%2 ≠ 0 := by omega
    simp [selected,other,j,h,Four.turn,Four.fromOne,Four.fromZero]
    omega
  · have j : (k+3)%2 = 0 := by omega
    simp [selected,other,j,h,Four.turn,Four.fromOne,Four.fromZero]
    omega

theorem imbalance (k : Nat) :
    (k%3=0 → other (full (k+1)) k = selected (full (k+1)) k+1) ∧
    (k%3≠0 → other (full (k+1)) k ≤ selected (full (k+1)) k) := by
  induction k using Nat.strongRecOn with
  | ind k ih =>
    match k with
    | 0 => decide
    | 1 => decide
    | 2 => decide
    | i+3 =>
      have b := ih i (by omega)
      have s := swapThree i
      omega

def loss (k : Nat) := if k%3=0 then 1 else 0

theorem selectedCount (k : Nat) :
    selected (full (k+1)) k+loss k = boundOdd (k+1) := by
  have h := fullOdd (k+1)
  have i := imbalance k
  have m : max (selected (full (k+1)) k) (other (full (k+1)) k)=boundOdd (k+1) := by
    unfold selected other
    split <;> omega
  unfold loss
  split <;> omega

theorem finishCount (k : Nat) (a : D) (par : a.val%2=(k+1)%2) :
    finish (some a) (full (k+1))+loss k = boundOdd (k+1) := by
  have h := selectedCount k
  unfold selected at h
  simp only [finish]
  split <;> split at h <;> omega

theorem centerCount (k : Nat) :
    finish (some (dig (shade 5 k))) (full (k+1))+loss k = boundOdd (k+1) := by
  apply finishCount
  rw [lastDigit]
  dsimp only [dig]
  split <;> omega

#print axioms centerCount
end DecimalAncestor.Rise
