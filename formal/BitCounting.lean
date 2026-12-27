import BitRecords
import AltPaths

/-! Count distinct ordered pairs of words, with no multiplicity
from the choice of input, offset or carries. -/
namespace Ribbon.Binary.Four
open Overlap Farey
set_option maxHeartbeats 14000000
set_option maxRecDepth 4096
variable {v n i j : Nat} {X Y : Word} {S : Nat → State} {c d : Nat → Bool}

open AltCount (Card)
variable {L : Lang}

theorem addBit (x : Nat) (h : Card L n) : Card (put x L) n :=
  h.image (fun xs => x::xs) (by intro a b e;exact (List.cons.inj e).2)

theorem noBits : Card nilWord 1 := Card.singleton [] (fun _ => Iff.rfl)

theorem twice (h : Card L n) : Card (loops L) (2*n) := by
  rw [Nat.two_mul]
  apply Card.union
    (addBit 0 (addBit 1 (addBit 0 (addBit 1 (addBit 0 (addBit 1 h))))))
    (addBit 1 (addBit 0 (addBit 1 (addBit 0 (addBit 1 (addBit 0 h))))))
  rintro _ ⟨_,_,rfl⟩ ⟨_,_,e⟩;simp at e

theorem choices (c : Card L 1) (n : Nat) : Card (insert L n) (2^n) := by
  induction n with
  | zero => exact c
  | succ n ih => rw [Nat.pow_succ,Nat.mul_comm,insert];exact twice ih

theorem complementTwice (xs : List Nat) : flip (flip xs)=xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    change bitFlip (bitFlip x)::flip (flip xs)=x::xs
    rw [ih,show bitFlip (bitFlip x)=x by unfold bitFlip;split <;> first | rfl | (split <;> omega)]

theorem doubleCount (h : Card (spec v) (2^n)) : Card (Occurs v) (2^(n+1)) := by
  have a := h.image (fun xs => (0,xs) : List Nat → Record) (by simp)
  have b := h.image (fun xs => (1,flip xs) : List Nat → Record) (by
    intro x y e
    have t := congrArg flip (congrArg Prod.snd e)
    simpa only [complementTwice] using t)
  rw [Nat.pow_succ,Nat.mul_two]
  apply (a.union b (by rintro _ ⟨_,_,rfl⟩ ⟨_,_,e⟩;simp at e)).change
  exact fun x => (bothSigns x).symm

theorem exactCount (hv : 3≤v) (kind : v%6=5 ∨ v%6=1) :
    Card (Occurs v) (2^((v+1)/6)) := by
  rcases kind with g|g
  · let k := (v-5)/6
    have e : v=6*k+5 := by unfold k;omega
    rw [show (v+1)/6=k+1 by omega,e]
    apply doubleCount
    have f : Card (five k) (2^k) :=
      addBit 0 (addBit 1 (addBit 0 (choices (addBit 1 (addBit 0 noBits)) k)))
    apply f.change;intro xs;simp [spec,fiveRule]
  let k := (v-7)/6
  have e : v=6*k+7 := by unfold k;omega
  rw [show (v+1)/6=k+1 by omega,e]
  apply doubleCount
  have f : Card (one k) (2^k) :=
    addBit 1 (addBit 0 (addBit 1 (addBit 0 (choices (addBit 1 (addBit 0 (addBit 1 noBits))) k))))
  apply f.change;intro xs;simp [spec,oneRule]

#print axioms exactCount
end Ribbon.Binary.Four
