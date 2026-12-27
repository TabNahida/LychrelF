import QuadFloor
import QuadSeven

/-! Sharp arrival times through seven and their consequences at arbitrary depths. -/
namespace Quaternary
open Coded Middle Shift Slow
set_option maxHeartbeats 7000000
variable {n k t : Nat}

def part (k : Nat) := if k=0 then 0 else if k=1 then 9 else if k=2 then 11 else 2*k+8

def window (k : Nat) := 22*(k/7) + part (k%7)

theorem partBound (k : Nat) (e : k≤7) : Bound k (part k) := by
  rcases show k=0 ∨ k=1 ∨ k=2 ∨ k=3 ∨ k=4 ∨ k=5 ∨ k=6 ∨ k=7 by omega with
    rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact noneYet
  · exact firstBound
  · exact twoByEleven
  · exact threeByFourteen
  · exact fourBySixteen
  · exact fiveByEighteen
  · exact sixByTwenty
  · exact sevenByTwentyTwo

theorem blocks (a : Nat) : Bound (7*a) (22*a) := by
  induction a with
  | zero => exact noneYet
  | succ a ih =>
    rw [show 7*(a+1)=7+7*a by omega,show 22*(a+1)=22*a+22 by omega]
    exact sevenByTwentyTwo.add ih

theorem windowBound (k : Nat) : Bound k (window k) := by
  have q : Bound (k%7+7*(k/7)) (22*(k/7)+part (k%7)) :=
    Bound.add (partBound (k%7) (by omega)) (blocks (k/7))
  rw [show k%7+7*(k/7)=k by omega] at q
  intro w h
  exact q h

theorem windowGrows (k : Nat) : window k < window (k+1) := by
  unfold window part
  repeat' split
  all_goals omega

theorem windowLiteral (a : Regime base 2 n) (l : window k≤t) : AtLeast n k t := by
  obtain ⟨w,e,h⟩ := track a
  cases k with
  | zero => exact ⟨w t,e t⟩
  | succ k =>
    have g := windowGrows k
    cases t with
    | zero => omega
    | succ t =>
      obtain ⟨x,f⟩ := actual (((windowBound k) h).keep h (show window k≤t by omega))
        (h t) (((windowBound (k+1)) h).keep h l)
      exact ⟨x,(e _).trans (congrArg (num 0) f)⟩

theorem windowSharp (low : 3≤k) (high : k≤7) :
    (∀ n, Regime base 2 n → AtLeast n k t) ↔ 2*k+8≤t := by
  constructor
  · exact fun h => (thirdSharp.2.2 k low t).mp (h _ thirdExample)
  · intro b n a
    apply windowLiteral a
    unfold window part
    repeat' split
    all_goals omega

#print axioms windowSharp
#print axioms windowLiteral
end Quaternary
