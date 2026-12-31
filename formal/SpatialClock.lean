import SpatialCompare
import GaugeColumns

namespace Spatial
open Middle (width low high pair upper lower next)
open Ordinary (orbit rev)
set_option maxHeartbeats 2000000
set_option maxRecDepth 8192
variable {b : Nat} (hb : 1<b) {a c d e g h i j k m n p q r s t u v w x y z : Nat}

open Guard.Budget (ten)
open DecimalRead (A G W O T one)

/-- Remaining credit for the sharp lower rate of decimal width growth. -/
def credit (a : Nat) :=
  if a ≤ 1 then 4 else if a ≤ 2 then 3 else if a ≤ 5 then 2 else if a ≤ 10 then 1 else 0

theorem budget (a h : Nat) (pos : 1≤a) (lim : a<19) (c : h<2) :
    1+credit (one a h) ≤ 4*DecimalRead.up a h + credit a := by
  have test : DecimalRead.each 18 (fun i => DecimalRead.each 2 (fun j =>
      decide (1+credit (one (i+1) j) ≤ 4*DecimalRead.up (i+1) j + credit (i+1)))) = true := by decide +kernel
  have u := DecimalRead.extract (DecimalRead.extract test (show a-1<18 by omega)) c
  simpa only [Nat.sub_add_cancel pos,decide_eq_true_eq] using u

theorem credit_le (a : Nat) : credit a≤4 ∧ (credit a=4 → a≤1) := by
  unfold credit
  repeat' first | omega | split

theorem rate (pos : 0<x) (t : Nat) :
    t+4*W x+credit (A (O x t)) ≤ 4*W (O x t)+credit (A x) := by
  induction t with
  | zero => exact Nat.le_of_eq (by rw [Nat.zero_add];rfl)
  | succ i ih =>
    have p := DecimalRead.at_pos pos i
    have u := budget (A (O x i)) (upper ten (O x i) 1) (DecimalRead.sumPos p)
      (Guard.Budget.qBound _ _) (Guard.Budget.hiBound _ 1)
    have v : G (O x i)=DecimalRead.up (A (O x i)) (upper ten (O x i) 1) := (Guard.Budget.highEq _ 0 p).1
    change i+1+4*W x+credit (A (T (O x i))) ≤ 4*W (T (O x i))+credit (A x)
    rw [DecimalRead.stepA p,DecimalRead.gain p,v]
    omega

theorem clock (h : Repeats ten x p t) (wide : p<W x) : t≤4*p := by
  have pos := Middle.positive ten (n:=x) (show 0<W x by omega)
  have r := rate pos t
  have w : W (O x t)<W x+p := span ten h wide
  have c := (credit_le (A x)).1
  omega

theorem decimal_row (h : Period ten x p) (small : 2*p≤W x) :
    ∃ i, i≤4*p+1 ∧ ¬Short ten (O x i) := by
  have q := h.1
  have px := Middle.positive ten (n:=x) (show 0<W x by omega)
  have u := rate px (4*p+1)
  have c := (credit_le (A x)).1
  exact long_row ten (by decide) h small
    (show W x+p ≤ W (O x (4*p+1)) by omega)

/-- Start at any time, including a time whose sum string has no short period. -/
theorem decimal_any (x : Nat) (s : Nat) :
    ∃ j, s≤j ∧ j≤s+2*W (O x s)+1 ∧ ¬Short ten (O x j) := by
  by_cases h : Short ten (O x s)
  · obtain ⟨p,sz,k⟩ := h
    obtain ⟨i,le,r⟩ := decimal_row k sz
    change 2*p≤W (O x s) at sz
    exact ⟨s+i,by omega,by omega,by rw [←DecimalRead.shift];exact r⟩
  exact ⟨s,by omega,by omega,h⟩

end Spatial
