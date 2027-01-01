import PellBandCount
import PellTriple

/-! A lower bound at every sufficiently large width for the exact
palindrome schedule of 196 through any fixed horizon. -/
namespace PellLengths
open Coded (lead value)
open Ordinary (orbit rev)
open PellMiddle (W tally)
open PellBound (agrees)
open PellCollar (family)
variable {L r : Nat} {P Q : W → Prop}

theorem mono (s : ∀ w, w.length=L → P w → Q w) : tally L P ≤ tally L Q := by
  have e := PellCount.split L P (fun w => ¬P w ∧ Q w) (fun _ _ p h => h.1 p)
  rw [PellCount.congr L Q (fun w => P w ∨ (¬P w ∧ Q w)),e]
  · omega
  intro w len
  have := s w len
  grind

def match196 (r : Nat) (w : W) := 0 < lead w ∧ agrees w r

theorem even (k : Nat) (room : PellFront.W (orbit 10 196 r) ≤ 2*k+5) :
    28*10^(53*(k+1)/49) ≤ tally (2*k+8) (match196 r) := by
  apply Nat.le_trans (PellBound.many k r room)
  apply mono
  exact fun _ _ h => ⟨h.1.1,h.2⟩

theorem odd (k : Nat) (room : PellFront.W (orbit 10 196 r) ≤ k+7) :
    149*10^(53*(k+3)/49) ≤ tally (2*(k+4)+9) (match196 r) := by
  apply Nat.le_trans (PellCollar.lower k)
  apply mono
  exact fun _ len m => ⟨m.1,PellCollar.agrees len m room⟩

theorem all_widths (large : 17 ≤ L) (room : 2*PellFront.W (orbit 10 196 r)+3 ≤ L) :
    10^(53*L/98-4) ≤ tally L (match196 r) := by
  rcases (show (∃ k, L=2*k+8) ∨ (∃ k, L=2*(k+4)+9) by
      by_cases e : L%2=0
      · exact .inl ⟨L/2-4,by omega⟩
      · exact .inr ⟨L/2-8,by omega⟩) with ⟨k,rfl⟩|⟨k,rfl⟩
  · apply Nat.le_trans _ (even k (by omega))
    apply Nat.le_trans (Nat.pow_le_pow_right (by decide : 0 < 10)
      (show 53*(2*k+8)/98-4 ≤ 53*(k+1)/49 by omega))
    omega
  · apply Nat.le_trans _ (odd k (by omega))
    apply Nat.le_trans (Nat.pow_le_pow_right (by decide : 0 < 10)
      (show 53*(2*(k+4)+9)/98-4 ≤ 2+53*(k+3)/49 by omega))
    rw [Nat.pow_add]
    omega

def avoids (r : Nat) (w : W) := 0 < lead w ∧
    ∀ i, i ≤ r → orbit 10 (value w) i ≠ rev 10 (orbit 10 (value w) i)

theorem many_avoiding (large : 17 ≤ L) (room : 2*PellFront.W (orbit 10 196 r)+3 ≤ L)
    (checked : ∀ i, i ≤ r → orbit 10 196 i ≠ rev 10 (orbit 10 196 i)) :
    10^(53*L/98-4) ≤ tally L (avoids r) := by
  apply Nat.le_trans (all_widths large room)
  apply mono
  exact fun _ _ h => ⟨h.1,fun i hi p => checked i hi ((h.2 i hi).mp p)⟩

end PellLengths
