import NineForce
import NineOpenRate
import PellSlot

/-! At level zero of the even graph we may insert two prescribed pairs
around an arbitrary string. The outside sum is 8 or 10, depending on
the chosen mode. The next sum may be 7 or 8 independently. -/
namespace Nine.Open
open PellMiddle
open PellRows (face)
set_option maxHeartbeats 600000
set_option maxRecDepth 8192
variable {x : Node} {u q : Nat}

def usable (x : Node) (u q : Nat) :=
  u ∈ x.states ∧ (q=8 ∨ q=10) ∧ force 9 u q 7=true ∧ force 9 u q 8=true

instance (x : Node) (u q : Nat) : Decidable (usable x u q) := by unfold usable; infer_instance

theorem free (h : usable x u q) (r : Nat) : 153*10^r ≤ total (r+4) 0 x := by
  let P := fun _ : W => True
  let A (n : Nat) := face [q,n] P
  have rows (n : Nat) : tally (r+4) (A n) = splits q*splits n*10^r := by
    have g : PellRows.prod [q,n] = splits q*splits n := by
      rw [PellRows.prod,PellRows.prod,PellRows.prod,Nat.mul_one]
    have c := PellRows.count r [q,n] P
    rw [show 2*([q,n] : List Nat).length=4 by rfl,
        show tally r P=10^r from PellSlot.all r,g] at c
    unfold A
    exact c
  have dis (w : W) (_ : w.length=r+4) (a : A 7 w) (b : A 8 w) : False :=
    (by decide : (7:Nat)≠8) (a.2.1.symm.trans b.2.1)
  have num : tally (r+4) (fun w => A 7 w ∨ A 8 w) = 153*10^r := by
    rw [PellCount.split _ _ _ dis,rows 7,rows 8,← Nat.add_mul]
    have val : splits q*splits 7+splits q*splits 8=153 := by
      rcases h.2.1 with rfl|rfl <;> decide +kernel
    rw [val]
  rw [total,Nat.mul_zero,Nat.zero_add]
  apply Nat.le_trans (Nat.le_of_eq num.symm)
  apply PellLengths.mono
  intro w len a
  obtain ⟨i,j,w,rfl⟩ := PellCut.unpad w (by clear h a; omega)
  rw [length] at len
  obtain ⟨d,e,w,rfl⟩ := PellCut.unpad w (by clear h a; omega)
  refine ⟨u,h.1,?_⟩
  rcases a with a|a
  · unfold A at a
    rw [PellRows.pair,PellRows.pair] at a
    exact forced i j d e a.1.symm a.2.1.symm h.2.2.1 w
  · unfold A at a
    rw [PellRows.pair,PellRows.pair] at a
    exact forced i j d e a.1.symm a.2.1.symm h.2.2.2 w

end Nine.Open
