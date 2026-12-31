import DawnProfile
import DecimalDelay

namespace DecimalRead.Back
open Guard.Budget (ten highEq lowEq qBound hiBound)
open Middle (pair high low upper lower width next)
set_option maxHeartbeats 3000000
set_option maxRecDepth 8192
variable {a b c d g h x y i j k m n p q r s t u v w : Nat}

open DecimalDelay (seen block add different out guard)

/-- With m steps remaining, the last ten growth bits require no
palindrome test. At m = 32 this guards the first 22 outputs. -/
def Plan (q : List Nat) (m w : Nat) := ∀ x, 0<x → seen x q.length=q →
    bits x m=w ∧ guard x (m-10)

theorem endPlan : Plan [] 0 0 := by
  intro x _ _
  exact ⟨rfl,fun _ u v => by omega⟩

def accepts (q : List Nat) (c : Nat) (a : List Nat) (m w v : Nat) : Prop :=
  a.length ≤ q.length ∧
  (out q c).take a.length = a ∧ (add q 0 c).top*2^m+v=w ∧
  (10≤m → different q c=true)

instance (q a : List Nat) (c m w v : Nat) : Decidable (accepts q c a m w v) := by
  unfold accepts
  infer_instance

theorem applyPlan {q a : List Nat} {c : Nat}
    (pa : Plan a m v) (ok : accepts q c a m w v) (hx : 0<x) (s : seen x q.length=q)
    (bit : upper ten x q.length=c) : bits x (m+1)=w ∧ guard x (m+1-10) := by
  obtain ⟨size,matchA,nextBit,neq⟩ := ok
  have tr := DecimalDelay.output hx q.length
  rw [s,bit] at tr
  have e : seen (T x) a.length = a := by
    rw [tr.1] at matchA
    rw [seen,DecimalDelay.take _ _ size] at matchA
    exact matchA
  have tail := pa _ (pos hx) e
  have g : (add q 0 c).top = G x := by
    have z := DecimalDelay.columns hx 0 q.length
    rw [Nat.zero_add,show lower ten x 0=0 from rfl,bit] at z
    rw [←s,seen,z]
  constructor
  · rw [bits.eq_2,tail.1,←g,nextBit]
  intro i p f
  cases i with
  | zero => omega
  | succ j =>
    rw [DecimalDelay.shift]
    by_cases j0 : j=0
    · subst j
      exact tr.2 (neq (by omega))
    exact tail.2 j (by omega) (by omega)

theorem branch {q a b : List Nat} {m : Nat} (l : Plan a m u) (r : Plan b m v)
    (check : accepts q 0 a m w u ∧ accepts q 1 b m w v) : Plan q (m+1) w := by
  intro x p e
  rcases Middle.bit ten (n:=x) (j:=q.length) with g|g
  · exact applyPlan l check.1 p e g
  · exact applyPlan r check.2 p e g

end DecimalRead.Back
