import PalParents

/-! Complete classification of binary width overlaps with palindromic
targets under VanLandingham's original convention. -/
namespace TriplePal
open Coded Ordinary BinaryOverlap PalEntrance RunCertificate
set_option maxRecDepth 24000
set_option maxHeartbeats 8200000

def rows : List Entry :=
  [(0b1010011011001,[]),(0b1010101101001,[]),(0b1010010101001,[]),
   (0b1010010010001,[]),(0b1011000110101,[]),(0b1011110011101,[]),
   (0b1011010101101,[13,14,15,16,16,17,17,18,18,19,19,20,20]),
   (0b1010100010101,[13,14,14]),(0b1001100101001,[]),(0b1001000001001,[13,14,14])]

def traceHit (x : Nat) : List Nat → Bool
  | [] => false
  | w::ws =>
    let r := fixedReverse 2 5 w x
    sized 2 5 w x && (if ws.isEmpty then x == r else traceHit (x+r) ws)

theorem reached {ws : List Nat} {x : Nat} (h : traceHit x ws=true) :
    ∃ t, t+1=ws.length ∧ orbit 2 x t = rev 2 (orbit 2 x t) := by
  induction ws generalizing x with
  | nil => contradiction
  | cons a ws ih =>
    rw [traceHit,Bool.and_eq_true] at h
    have r := (sized_ok two h.1).2.2
    cases ws with
    | nil => exact ⟨0,rfl,(beq_iff_eq.mp h.2).trans r.symm⟩
    | cons w ws =>
      obtain ⟨t,e,z⟩ := ih h.2
      exact ⟨t+1,by simp at e ⊢; omega,by rw [VanLandingham.shift,r]; exact z⟩

def blocked (p : Entry) :=
  (sized 2 5 13 p.1 && decide (p.1 ≠ fixedReverse 2 5 13 p.1)) ||
  (decide (1 < p.2.length) && traceHit p.1 p.2)

theorem complete : (images 13 &&& images 12) = bits rows ∧ rows.all blocked=true :=
  by decide +kernel

theorem missing : ¬ pairedAt 13 := by
  rintro ⟨y,⟨_,⟨_,ax,dx,ex⟩,⟨_,az,dz,ez⟩⟩,p,w⟩
  have a := found ax
  have b := found az
  rw [dx,ex] at a
  rw [dz,ez] at b
  have flag : (bits rows).testBit y=true := by
    rw [← complete.1,Nat.testBit_and,a,b]
    rfl
  obtain ⟨ws,u⟩ := recorded _ flag
  have z := List.all_eq_true.mp complete.2 (y,ws) u
  simp only [blocked,Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq] at z
  rcases z with ⟨q,e⟩|⟨n,c⟩
  · exact e (p.symm.trans (sized_ok two q).2.2)
  · obtain ⟨t,r,h⟩ := reached c
    exact w.2 t (by omega) h

theorem widths (d : Nat) : pairedAt d ↔ (6 ≤ d ∧ d%2=0) ∨ (15 ≤ d ∧ d%2=1) := by
  constructor
  · intro e
    by_cases small : d < 12
    · obtain ⟨_,p,_,v⟩ := e
      have := (BinaryOverlap.small small p v).1
      omega
    have ne : d ≠ 13 := by rintro rfl; exact missing e
    omega
  · rintro (a|a)
    · rw [show d=2*((d-6)/2)+6 by omega]
      exact pairEven _
    · rw [show d=2*((d-15)/2)+15 by omega]
      exact pairOdd _

#print axioms short
#print axioms widths
end TriplePal
