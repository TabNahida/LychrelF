import CarryDifference
import OneSharp

/-! The dyadic formula can last one extra addition exactly when
neither zeros nor ones occur in internal runs of length two. -/
namespace OneShift
open ColumnTape Ordinary
set_option maxHeartbeats 3000000
variable {b d t j p q r s : Nat} {c : Nat → Nat}

def Wide (d : Nat) (c : Nat → Nat) := ∀ i, i≤d →
  ¬(c i=0 ∧ c (i+1)=1 ∧ c (i+2)=1 ∧ c (i+3)=0) ∧
  ¬(c i=1 ∧ c (i+1)=0 ∧ c (i+2)=0 ∧ c (i+3)=1)

theorem Quad.extra (e : Quad p q r s) (over : b<2*t) (fit : t<b) :
    (b*q≤weight b t p q r s+p ∧ weight b t p q r s+p<b*q+b) ↔
    ¬(p=0 ∧ q=1 ∧ r=1 ∧ s=0) ∧ ¬(p=1 ∧ q=0 ∧ r=0 ∧ s=1) := by
  obtain ⟨p0,q0,r0,s0⟩ := e.bits
  unfold Quad smooth at e
  rcases p0 with rfl|rfl <;> rcases q0 with rfl|rfl <;>
    rcases r0 with rfl|rfl <;> rcases s0 with rfl|rfl <;>
    simp [weight,Nat.mul_two] <;> omega

namespace Mask
variable (h : Mask d c)
include h

theorem offset (hb : 2<b) : seed b d c=(b*b-1)*back b d c := by
  have a := difference (b:=b) (d:=d) (u:=raw b 1 c) (v:=settled b 1 c) (c:=c)
    (by omega) (fun i hi => h.symmetric _ _ (by omega))
    (h.normal (t:=1) (by decide) (by omega : 2*1≤b)).2
    (by rw [(h.ends b 1).2.2];decide) h.zero h.last.2.1
    (fun i hi => ((h.quad hi).normalize (by decide : 1≤1) (by omega : 2*1≤b)).1)
  change term b 1 d c=rev b (term b 1 d c)+(b*b-1)*back b d c at a
  rw [h.firstTerm hb,revTimes hb] at a
  have z := h.realize hb
  rw [orbit,orbit] at z
  omega

theorem more (hb : 2<b) (over : b<2*t) (fit : t<b) :
    term b t d c=rev b (term b t d c)+seed b d c ↔ Wide d c := by
  have a := h.offset hb
  have s : 1≤t := by omega
  have l := (h.ends b t).1
  have g (i : Nat) (hi : i≤d) : raw b t c i=raw b t c (d-i) :=
    h.symmetric _ _ (i:=i) (by omega)
  have r (i : Nat) (hi : i<d+1) : raw b t c i+2≤2*b :=
    (h.quad (i:=i) (by omega)).range s (by omega)
  rw [a]
  constructor
  · intro eq i hi
    apply ((h.quad hi).extra over fit).mp
    exact force hb g r (by omega) (by omega) h.bit h.last.2.1 eq i hi
  · intro wide
    have col (i : Nat) (hi : i≤d) :
        raw b t c i+c i=settled b t c i+b*c (i+1) ∧ settled b t c i<b := by
      have z := ((h.quad hi).extra over fit).mpr (wide i hi)
      unfold raw settled out
      omega
    exact difference (by omega) g (v:=settled b t c)
      (fun i hi => (col i (by omega)).2)
      (by rw [(h.ends b t).2.2];omega) h.zero h.last.2.1 (fun i hi => (col i hi).1)

theorem bonus (hb : 2<b) (over : b<2^(j+1)) (fit : 2^j<b) :
    orbit b (seed b d c) (j+2)=(1+(b-1)*2^(j+1))*seed b d c ↔ Wide d c := by
  rw [Nat.pow_succ'] at over ⊢
  have x := h.expression hb (Nat.two_pow_pos j) (Nat.le_of_lt fit)
  rw [orbit,h.reach hb (Nat.le_of_lt fit),←h.more hb over fit]
  rw [Nat.mul_left_comm (b-1) 2,Nat.add_mul,Nat.one_mul,Nat.mul_assoc 2]
  rw [Nat.add_mul,Nat.one_mul] at x
  omega

end Mask
end OneShift
