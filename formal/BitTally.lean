import BitRows
import BitTrace

/-! An exact formula for the number of repeatable high words.
Keep only the low phase 01. The other phase follows by complementation. -/
namespace Ribbon.Binary.Loop
open Overlap Farey Farey.AltCount Four
set_option maxHeartbeats 12000000
set_option maxRecDepth 4096
variable {n v i x s t : Nat} {Y : Word} {xs : List Nat}

def A : Nat → Int
  | 0 => 2
  | 1 => 3
  | k+2 => 3*A (k+1)-A k

def B : Nat → Int
  | 0 => 3
  | 1 => 2
  | 2 => 2
  | k+3 => 2*B (k+2)-B (k+1)+B k

theorem begins : ∀ k : Fin 6,
    (initials (k.val+1) 0 : Int)+B (k.val+1)=A (k.val+1)+1 := by decide +kernel

theorem formula (pos : 0<n) : (total n 0 : Int)+B n=A n+1 := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases small : n≤6
    · rw [agrees (by omega) (by decide)]
      have d := begins ⟨n-1,by omega⟩
      dsimp only at d
      rwa [Nat.sub_add_cancel pos] at d
    let k := n-7
    have e : n=k+7 := by unfold k;omega
    rw [e]
    have z := recurrence (by decide : 0<38) k
    unfold Linear at z
    have d1 := ih (k+1) (by omega) (by omega)
    have d2 := ih (k+2) (by omega) (by omega)
    have d3 := ih (k+3) (by omega) (by omega)
    have d4 := ih (k+4) (by omega) (by omega)
    have d5 := ih (k+5) (by omega) (by omega)
    have d6 := ih (k+6) (by omega) (by omega)
    have a3 : A (k+3)=3*A (k+2)-A (k+1) := by rw [A]
    have a4 : A (k+4)=3*A (k+3)-A (k+2) := by rw [A]
    have a5 : A (k+5)=3*A (k+4)-A (k+3) := by rw [A]
    have a6 : A (k+6)=3*A (k+5)-A (k+4) := by rw [A]
    have a7 : A (k+7)=3*A (k+6)-A (k+5) := by rw [A]
    have b4 : B (k+4)=2*B (k+3)-B (k+2)+B (k+1) := by rw [B]
    have b5 : B (k+5)=2*B (k+4)-B (k+3)+B (k+2) := by rw [B]
    have b6 : B (k+6)=2*B (k+5)-B (k+4)+B (k+3) := by rw [B]
    have b7 : B (k+7)=2*B (k+6)-B (k+5)+B (k+4) := by rw [B]
    omega

def tally (v : Nat) :=
  if v%2=0 then (A (v/2)+1-B (v/2)).toNat else oddCount v

theorem exactTally (h : 0<v) : Card (Allows v) (tally v) := by
  unfold tally
  split
  · next even =>
    have a := formula (by omega : 0<v/2)
    have e : (A (v/2)+1-B (v/2)).toNat=total (v/2) 0 := by omega
    rw [e,total,show 2*(v/2)=v by omega]
    exact evenWords h even
  exact oddCard (by omega)

#print axioms exactTally
end Ribbon.Binary.Loop
