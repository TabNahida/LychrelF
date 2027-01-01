import PellOrbit

/-! A uniform lower bound that uses only integer inequalities. -/
namespace PellBound
open PellMiddle (pell off tally W)
open PellRows (source)
open Ordinary (orbit rev)
open Coded (value)
set_option maxHeartbeats 2400000
set_option maxRecDepth 8192

theorem ratio (k : Nat) : 70*pell (k+4) ≤ 29*pell (k+5) := by
  match k with
  | 0 => decide
  | 1 => decide
  | k+2 =>
    have a := ratio k
    have b : 70*pell (k+5) ≤ 29*pell (k+4+2) := ratio (k+1)
    rw [pell.eq_3 (k+4)] at b
    rw [show k+2+4=k+4+2 by omega,show k+2+5=k+5+2 by omega,
        pell.eq_3 (k+5),pell.eq_3 (k+4)]
    rw [show k+4+1=k+5 by omega] at b ⊢
    omega

private theorem next (k : Nat) (pos : 4 ≤ k) :
    350*(3*off k) ≤ 29*(3*off (k+1)) := by
  have h := ratio (k-4)
  rw [show k-4+4=k by omega,show k-4+5=k+1 by omega] at h
  have e := Nat.mul_le_mul_left (5^k) h
  rw [off,off,Nat.pow_succ]
  grind

theorem power (k : Nat) (pos : 0 < k) : 10^(53*k) ≤ (3*off k)^49 := by
  induction k with
  | zero => omega
  | succ k ih =>
    by_cases p : 4 ≤ k
    · have a := ih (by omega)
      have b : 29^49*10^53 ≤ 350^49 := by decide +kernel
      apply Nat.le_of_mul_le_mul_left _ (by decide : 0 < 29^49)
      calc
        29^49*10^(53*(k+1)) = 29^49*10^53*10^(53*k) := by
          rw [Nat.mul_succ,Nat.pow_add]; ac_rfl
        _ ≤ 350^49*(3*off k)^49 := Nat.mul_le_mul b a
        _ = (350*(3*off k))^49 := (Nat.mul_pow ..).symm
        _ ≤ (29*(3*off (k+1)))^49 := Nat.pow_le_pow_left (next k p) _
        _ = 29^49*(3*off (k+1))^49 := Nat.mul_pow ..
    · rcases (show k=0 ∨ k=1 ∨ k=2 ∨ k=3 by omega) with rfl|rfl|rfl|rfl <;>
        decide +kernel

theorem floor (k : Nat) (pos : 0 < k) : 10^(53*k/49) ≤ 3*off k := by
  apply (Nat.pow_le_pow_iff_left (by decide : 49≠0)).mp
  rw [← Nat.pow_mul]
  exact Nat.le_trans (Nat.pow_le_pow_right (by decide : 0 < 10) (Nat.div_mul_le_self _ _))
    (power k pos)

theorem large (k : Nat) :
    28*10^(53*(k+1)/49) ≤ tally (2*k+8) (source (2*k+1)) := by
  have cnt := (PellTotal.counts (2*k+1)).1
  rw [show 2*k+1+1=2*(k+1) by omega,(PellMiddle.even_count _).2.2.2] at cnt
  rw [show 2*k+8=2*k+1+7 by omega,cnt]
  have h := floor (k+1) (by omega)
  omega

def agrees (w : W) (r : Nat) := ∀ i, i ≤ r →
    (orbit 10 (value w) i = rev 10 (orbit 10 (value w) i) ↔
      orbit 10 196 i = rev 10 (orbit 10 196 i))

theorem many (k r : Nat) (room : PellFront.W (orbit 10 196 r) ≤ 2*k+5) :
    28*10^(53*(k+1)/49) ≤
      tally (2*k+8) (fun w => source (2*k+1) w ∧ agrees w r) := by
  rw [PellCount.congr _ _ (source (2*k+1))]
  · exact large k
  intro w _
  constructor
  · exact And.left
  · intro e
    have pos := (PellRows.size e.1).2.1
    exact ⟨e,fun _ u => PellOrbit.all_steps pos e.2 room u⟩

end PellBound
