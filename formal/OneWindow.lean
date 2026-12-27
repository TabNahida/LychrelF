import OneRecover

/-! The unnormalized row for the multiplier 1+(b-1)t is symmetric.
For 2t≤b its normalized form has a particularly simple borrow rule. -/
namespace OneShift
open ColumnTape
set_option maxHeartbeats 2600000
set_option maxRecDepth 8192
variable {b t d i p q r s : Nat} {c : Nat → Nat}

def Quad (p q r s : Nat) := p≤1 ∧ q≤1 ∧ r≤1 ∧ s≤1 ∧ smooth p q r ∧ smooth q r s

def weight (b t p q r s : Nat) := (t-1)*(p+s)+(b-t)*(q+r)

def out (b t p q r s : Nat) := weight b t p q r s + p - b*q

def raw (b t : Nat) (c : Nat → Nat) (i : Nat) :=
  weight b t (c i) (c (i+1)) (c (i+2)) (c (i+3))

def settled (b t : Nat) (c : Nat → Nat) (i : Nat) :=
  out b t (c i) (c (i+1)) (c (i+2)) (c (i+3))

def term (b t d : Nat) (c : Nat → Nat) := num b (d+1) (raw b t c)

theorem Quad.bits (e : Quad p q r s) :
    (p=0 ∨ p=1) ∧ (q=0 ∨ q=1) ∧ (r=0 ∨ r=1) ∧ (s=0 ∨ s=1) := by
  unfold Quad at e
  omega

local macro "patterns" h:ident : tactic =>
  `(tactic| (obtain ⟨p0,q0,r0,s0⟩ := Quad.bits $h
             have clean := $h
             unfold Quad smooth at clean
             rcases p0 with xp|xp <;> rcases q0 with xq|xq <;>
               rcases r0 with xr|xr <;> rcases s0 with xs|xs <;>
               simp only [xp,xq,xr,xs,out,weight,Nat.reduceAdd,Nat.mul_zero,Nat.mul_one,
                 Nat.add_zero,Nat.zero_add,Nat.mul_two,true_and,and_true,true_implies] <;> omega))

theorem Quad.range (e : Quad p q r s) (small : 1≤t) (fit : t≤b) :
    weight b t p q r s+2≤2*b := by
  patterns e

theorem Quad.base (e : Quad p q r s) (hb : 2<b) :
    out b 1 p q r s=(b-2)*r + (p+r-q) := by
  patterns e

theorem Quad.normalize (e : Quad p q r s) (small : 1≤t) (fit : 2*t≤b) :
    weight b t p q r s + p = out b t p q r s + b*q ∧ out b t p q r s < b ∧
      out b t p q r s + out b t s r q p = weight b (2*t) p q r s := by
  patterns e

/-- At the first possible time, at most two ones fit in each window
unless t=b. Two ones separated by two zeros require b+1=2t. -/
def Fits (b t p q r s : Nat) :=
  p+q+r+s≤(if b=t then 3 else 2) ∧ (p=1 → q=0 → r=0 → s=1 → b+1=2*t)

theorem Quad.fits (e : Quad p q r s) (hb : 2<b) (over : b<2*t) (fit : t≤b) :
    weight b t p q r s<b ↔ Fits b t p q r s := by
  unfold Fits
  split <;> patterns e

theorem linear (small : 1≤t) (fit : t≤b) (hb : 2<b) (p q r s : Nat) :
    weight b t p q r s + (t-1)*weight b 1 p q r s =
      weight b 1 p q r s + (t-1)*weight b 2 p q r s := by
  have h : (b-t)+(t-1)*(b-1)=(b-1)+(t-1)*(b-2) := by
    rw [show b-1=b-2+1 by omega,Nat.mul_add (t-1),Nat.mul_one]
    omega
  unfold weight
  simp only [Nat.reduceSub,Nat.zero_mul,Nat.one_mul,Nat.zero_add,Nat.mul_add (t-1)]
  have v := congrArg (·*(q+r)) h
  simp only [Nat.add_mul,Nat.mul_assoc] at v
  omega

namespace Mask
variable (h : Mask d c)
include h

theorem quad (hi : i≤d) : Quad (c i) (c (i+1)) (c (i+2)) (c (i+3)) :=
  ⟨h.bit _,h.bit _,h.bit _,h.bit _,h.runs i (by omega),h.runs (i+1) (by omega)⟩

theorem sym4 (hi : i≤d) : c (d-i)=c (i+3) ∧ c (d-i+1)=c (i+2) ∧
    c (d-i+2)=c (i+1) ∧ c (d-i+3)=c i := by
  have a := h.sym i (by omega)
  have v := h.sym (i+1) (by omega)
  have w := h.sym (i+2) (by omega)
  have z := h.sym (i+3) (by omega)
  rw [show d+3-(i+3)=d-i by omega] at z
  rw [show d+3-(i+2)=d-i+1 by omega] at w
  rw [show d+3-(i+1)=d-i+2 by omega] at v
  rw [show d+3-i=d-i+3 by omega] at a
  exact ⟨z.symm,w.symm,v.symm,a.symm⟩

theorem symmetric (b t : Nat) (hi : i<d+1) :
    raw b t c i=raw b t c (d+1-1-i) := by
  obtain ⟨a,f,g,j⟩ := h.sym4 (i:=i) (by omega)
  unfold raw weight
  rw [Nat.add_sub_cancel,a,f,g,j,Nat.add_comm (c (i+3)),Nat.add_comm (c (i+2))]

theorem ends (b t : Nat) :
    raw b t c 0=t-1 ∧ settled b t c 0=t-1 ∧ settled b t c d=t-1+1 := by
  obtain ⟨a,f,g,j⟩ := h.last
  simp [raw,settled,weight,out,h.zero,h.one,h.two,h.first,a,f,g,j]

theorem normal (small : 1≤t) (fit : 2*t≤b) :
    term b t d c=num b (d+1) (settled b t c) ∧ Legal b (d+1) (settled b t c) := by
  have e := transfer (d:=d+1) (b:=b) (u:=raw b t c) (v:=settled b t c) (c:=c)
    (fun i hi => ((h.quad (i:=i) (by omega)).normalize small fit).1)
  rw [h.zero,h.last.2.1,Nat.mul_zero,Nat.add_zero,Nat.add_zero] at e
  exact ⟨e,fun i hi => ((h.quad (i:=i) (by omega)).normalize small fit).2.1⟩

theorem firstTerm (hb : 2<b) : term b 1 d c=b*seed b d c := by
  rw [(h.normal (t:=1) (by decide) (by omega : 2*1≤b)).1,←h.value]
  exact equal (fun i hi => (h.quad (i:=i) (by omega)).base hb)

end Mask
end OneShift
