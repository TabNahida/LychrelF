import NineDecimal
import SeparatedCheckpoint

namespace NineDecimal
open Guard.Budget (ten)
open Separated (quiet guarded)
open Nine (ready gap exponent)
open Ordinary (orbit)
open PellLengths (avoids)
open PellMiddle (tally)
variable {L t h u : Nat}
set_option maxHeartbeats 3000000

theorem checkpoint (s : ready L) (first : quiet 10 196 t)
    (room : PellFront.W (orbit 10 196 t) ≤ L-3-L%2)
    (known : h ≤ PellFront.W (orbit 10 196 t))
    (second : guarded ten (orbit 10 196 t) h u) :
    10^exponent L ≤ tally L (avoids (t+u)) := by
  apply Nat.le_trans (spaced s)
  apply PellLengths.mono
  intro w _ a
  have width : PellFront.W (orbit 10 196 t) ≤ gap L+8 := by
    unfold gap; unfold ready at s
    omega
  have ok := Separated.checkpoint ten (by decide : 0 < 196) first width known second
  exact ⟨a.1,fun i l p => ok i l ((Nine.sync a i).mp p)⟩

theorem from100 (s : 41388550 ≤ L) (first : quiet 10 196 100000000)
    (size : PellFront.W (orbit 10 196 100000000) = 41388546)
    (known : h ≤ 41388546)
    (second : guarded ten (orbit 10 196 100000000) h u) :
    10^exponent L ≤ tally L (avoids (100000000+u)) := by
  apply checkpoint (h:=h) (by unfold ready; omega) first _ _ second
  · rw [size]; omega
  · rw [size]; exact known

theorem at_width (first : quiet 10 196 100000000)
    (size : PellFront.W (orbit 10 196 100000000) = 41388546)
    (known : h ≤ 41388546)
    (second : guarded ten (orbit 10 196 100000000) h u) :
    10^25453950 ≤ tally 41388550 (avoids (100000000+u)) := by
  have a := from100 (Nat.le_refl 41388550) first size known second
  rw [show exponent 41388550 = 25453950 by decide +kernel] at a
  exact a

end NineDecimal
