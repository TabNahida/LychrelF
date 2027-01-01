import PellTransfer
import PellLengths

/-! Transfer an entire finite zero-padding guarantee to exponentially
many more inputs. The horizon is an explicit hypothesis. -/
namespace PellPack
open PellMiddle
open PellCollar (path frame)
open PellLengths (avoids)
open PellFront (T target)
open Coded (value)
open DecimalDelay (guard)
open DecimalDelay.Padded196 (start)
open Ordinary (rev orbit)
open Classical
set_option maxHeartbeats 3000000
set_option maxRecDepth 8192

private theorem one : tally 1 PellSlot.eligible=2 := by
  have c (P : W → Prop) (h : ∀ j : D, P [j] ↔ 5 ≤ j.val+j.val ∧ j.val+j.val ≤ 8) :
      tally 1 P = 2 := by
    rw [tally]
    have e (j : D) : (if P [j] then 1 else 0 : Nat) =
        if 5 ≤ j.val+j.val ∧ j.val+j.val ≤ 8 then 1 else 0 := by
      by_cases s : P [j]
      · rw [ite_eq_left s,ite_eq_left ((h j).mp s)]
      · rw [ite_eq_right s,ite_eq_right (mt (h j).mpr s)]
    simp only [e]
    decide +kernel
  apply c
  intro j
  rfl

theorem centres (m : Nat) : 2*10^m ≤ tally (m+1) PellSlot.ready := by
  apply Nat.le_trans _ (PellLengths.mono (P:=PellSlot.eligible) _)
  · cases m with
    | zero => rw [one]; decide
    | succ m => rw [PellSlot.count,Nat.pow_succ]; omega
  · intro w h e
    cases m with
    | zero => exact PellSlot.single w h e
    | succ m => exact PellSlot.sufficient w (by omega) e

theorem frames (P : W → Prop) (m g : Nat) :
    56*tally m P*off (g+3) ≤ tally (2*(g+4)+m+6) (frame P (g+4)) := by
  have a := PellCollar.exact_frames P m (g+3)
  have b := Nat.mul_le_mul_left (tally m P*5^(g+3)) (PellCollar.pell_lower g)
  rw [Nat.pow_succ] at a
  rw [off]
  grind

theorem growth (m g : Nat) : 3*10^(m+1+53*(g+3)/49) ≤
    tally (2*(g+4)+(m+1)+6) (frame PellSlot.ready (g+4)) := by
  apply Nat.le_trans _ (frames _ _ _)
  have e := Nat.mul_le_mul (centres m) (PellBound.floor (g+3) (by omega))
  rw [Nat.pow_add,Nat.pow_succ 10 m]
  grind

theorem inherited {w : W} {m g t : Nat}
    (u : ∀ v, guard (start (g+1) v) t) (len : w.length=2*(g+1)+m+6)
    (e : frame PellSlot.ready (g+1) w) : avoids t w := by
  obtain ⟨v,_,_,a,b⟩ := merge len e
  refine ⟨e.1,?_⟩
  intro i hi
  by_cases h : i < 3
  · exact (a i h).1
  · rw [b i (by omega)]
    exact u v i (by omega) hi

private theorem target0 (g : Nat) :
    orbit 10 (start (g+1) []) 3 = target (2*g+1) := by
  have a : start (g+1) []=Separated.twin 10 196 (2*(g+1)+3) := by
    rw [DecimalDelay.Padded196.formula]
    simp [Separated.twin,value,Coded.fromLow]
  have l : PellFront.W (orbit 10 196 3)=4 := by rw [PellOrbit.start]; decide +kernel
  rw [a,Separated.twin_orbit ten (by decide : 0 < 196)
       (show PellFront.W (orbit 10 196 3) ≤ 2*(g+1)+3 by omega) (Nat.le_refl 3),
      PellOrbit.start,Separated.twin,target,show 2*(g+1)+3=2*g+1+4 by omega,
      Nat.mul_add,Nat.mul_one]

theorem empty_middle (g t : Nat) (u : guard (start (g+1) []) t) :
    28*10^(53*(g+1)/49) ≤ tally (2*g+8) (avoids t) := by
  apply Nat.le_trans (PellBound.large g)
  apply PellLengths.mono
  intro w _ h
  refine ⟨h.1,?_⟩
  intro i hi
  obtain ⟨a,b,c⟩ := PellOrbit.before (PellRows.size h.1).2.1 h.2
  by_cases lo : 3 ≤ i
  · obtain ⟨s,rfl⟩ := Nat.exists_eq_add_of_le lo
    have eq : orbit 10 (value w) 3 = orbit 10 (start (g+1) []) 3 :=
      h.2.trans (target0 g).symm
    rw [PellOrbit.offset,eq,← PellOrbit.offset]
    exact u _ (by omega) hi
  · rcases (show i=0 ∨ i=1 ∨ i=2 by omega) with rfl|rfl|rfl
    · exact a
    · exact b
    · exact c

theorem many (g r t : Nat) (u : ∀ v, guard (start (g+4) v) t) :
    3*10^(r+53*(g+3)/49) ≤ tally (2*(g+4)+6+r) (avoids t) := by
  cases r with
  | zero =>
    have a := empty_middle (g+3) t (u [])
    have e := Nat.pow_le_pow_right (by decide : 0 < 10)
      (show 53*(g+3)/49 ≤ 53*(g+3+1)/49 by omega)
    rw [show 2*(g+4)+6+0=2*(g+3)+8 by omega,Nat.zero_add]
    omega
  | succ m =>
    rw [show 2*(g+4)+6+(m+1)=2*(g+4)+(m+1)+6 by omega]
    apply Nat.le_trans (growth m g)
    exact PellLengths.mono (fun _ len e => inherited (g:=g+3) (m:=m+1) u len e)

end PellPack
