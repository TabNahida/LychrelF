import OneWindow

/-! Before the first possible palindrome, the orbit follows a linear
formula with dyadic parameter. The same formula includes the boundary. -/
namespace OneShift
open ColumnTape Ordinary
set_option maxHeartbeats 2800000
variable {b t d j x : Nat} {c : Nat → Nat}

theorem revTimes (hb : 2<b) (x : Nat) : rev b (b*x)=rev b x := by
  by_cases h : x=0
  · simp [h]
  have a : 0<b*x := Nat.mul_pos (by omega) (by omega)
  unfold rev
  conv => lhs; rw [revAcc,dite_eq_left ⟨by omega,a⟩]
  simp [Nat.mul_div_cancel_left _ (show 0<b by omega)]

theorem linearValue (hb : 2<b) (small : 1≤t) (fit : t≤b) (d : Nat) (c : Nat → Nat) :
    term b t d c+(t-1)*term b 1 d c=term b 1 d c+(t-1)*term b 2 d c := by
  unfold term
  rw [←times,←times,←plus,←plus]
  exact equal (fun i _ => linear small fit hb _ _ _ _)

namespace Mask
variable (h : Mask d c)
include h

theorem double (hb : 2<b) (small : 1≤t) (fit : 2*t≤b) :
    term b t d c+rev b (term b t d c)=term b (2*t) d c := by
  obtain ⟨eq,ok⟩ := h.normal small fit
  have top : 0<settled b t c (d+1-1) := by rw [Nat.add_sub_cancel,(h.ends b t).2.2];omega
  rw [eq,reverseNum (by omega) ok top (by omega),←plus]
  apply equal
  intro i hi
  obtain ⟨a,f,g,z⟩ := h.sym4 (i:=i) (by omega)
  unfold mirror settled
  rw [Nat.add_sub_cancel,a,f,g,z]
  exact ((h.quad (i:=i) (by omega)).normalize small fit).2.2

theorem expression (hb : 2<b) (small : 1≤t) (fit : t≤b) :
    term b t d c = (1+(b-1)*t)*seed b d c := by
  let x := seed b d c
  have a := h.double (t:=1) hb (by decide) (by omega)
  rw [h.firstTerm hb,revTimes hb] at a
  have m := h.realize hb
  change x+rev b x=b*x at m
  have p : rev b x=(b-1)*x := by
    have e : (b-1)*x+x=b*x := by rw [←Nat.succ_mul,show (b-1).succ=b by omega]
    omega
  have f := linearValue hb small fit d c
  change b*x+rev b x=term b 2 d c at a
  rw [h.firstTerm hb,←a,Nat.mul_add (t-1)] at f
  change term b t d c+(t-1)*(b*x)=b*x+((t-1)*(b*x)+(t-1)*rev b x) at f
  have z : term b t d c=x+t*rev b x := by
    have k : (t-1)*rev b x+rev b x=t*rev b x := by
      rw [←Nat.succ_mul,show (t-1).succ=t by omega]
    omega
  rw [z,p,Nat.add_mul,Nat.one_mul,Nat.mul_comm (b-1) t,Nat.mul_assoc]

theorem reach (hb : 2<b) (fit : 2^j≤b) :
    orbit b (seed b d c) (j+1)=term b (2^j) d c := by
  induction j with
  | zero => rw [h.realize hb,Nat.pow_zero,h.firstTerm hb]
  | succ j ih =>
    rw [Nat.pow_succ'] at fit
    rw [orbit,ih (by omega),Nat.pow_succ']
    exact h.double hb (Nat.two_pow_pos j) (by omega)

theorem early (hb : 2<b) (small : 1≤t) (fit : 2*t≤b) :
    rev b (term b t d c)≠term b t d c := by
  obtain ⟨eq,ok⟩ := h.normal small fit
  have top : 0<settled b t c (d+1-1) := by rw [Nat.add_sub_cancel,(h.ends b t).2.2];omega
  rw [eq]
  intro pal
  have p := palDigits (by omega) ok top (by omega) pal 0 (by omega)
  rw [Nat.add_sub_cancel,Nat.sub_zero,(h.ends b t).2.1,(h.ends b t).2.2] at p
  omega

theorem boundary (hb : 2<b) (over : b<2*t) (fit : t≤b) :
    rev b (term b t d c)=term b t d c ↔
      ∀ i, i≤d → Fits b t (c i) (c (i+1)) (c (i+2)) (c (i+3)) := by
  have small : 1≤t := by omega
  have sym := fun i hi => h.symmetric b t (i:=i) hi
  have bound := fun i (hi : i<d+1) => (h.quad (i:=i) (by omega)).range small fit
  have u := (h.ends b t).1
  rw [term,ColumnTape.palindrome hb (by omega) sym bound (by omega) (by omega)]
  constructor
  · intro f i hi
    exact ((h.quad hi).fits hb over fit).mp (f i (by omega))
  · intro f i hi
    exact ((h.quad (i:=i) (by omega)).fits hb over fit).mpr (f i (by omega))

end Mask

theorem formula (hb : 2<b) (pos : 0<x) (hit : orbit b x 1=b*x) (fit : 2^j≤b) :
    orbit b x (j+1)=(1+(b-1)*2^j)*x := by
  obtain ⟨c,h,e⟩ := necessary hb pos hit
  exact (congrArg (fun z => orbit b z (j+1)) e.symm).trans
    ((h.reach hb fit).trans ((h.expression hb (Nat.two_pow_pos j) fit).trans
      (congrArg ((1+(b-1)*2^j)*·) e)))

theorem lowerBound (hb : 2<b) (pos : 0<x) (hit : orbit b x 1=b*x) (fit : 2^j≤b) :
    rev b (orbit b x j) ≠ orbit b x j := by
  cases j with
  | zero =>
    change rev b x≠x
    change x+rev b x=b*x at hit
    intro e
    have t := Nat.mul_lt_mul_of_pos_right hb pos
    omega
  | succ j =>
    obtain ⟨c,h,e⟩ := necessary hb pos hit
    rw [Nat.pow_succ'] at fit
    rw [←e,h.reach hb (by omega)]
    exact h.early hb (Nat.two_pow_pos j) fit

#print axioms formula
#print axioms lowerBound
end OneShift
