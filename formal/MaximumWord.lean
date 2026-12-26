import MiddleBound

/-!
The digits of a small multiple of b^D - 1. In most-significant-first
order the ends are a word and its digitwise complement, with high
digits filling the gap. This file is independent of the particular
trajectories analysed in Repdigits.
-/
namespace Maximum
open Coded
open Middle (width next)
variable {b : Nat} (hb : 1 < b)

def top : Fin b := ⟨b-1,by omega⟩
def flip (x : Fin b) : Fin b := ⟨b-1-x.val,by omega⟩
def fill (j : Nat) : Word b := List.replicate j (top hb)
def prefixWord (u : Nat) := (digits hb u).reverse
def pack (D u : Nat) : Word b :=
  prefixWord hb u ++ (fill hb (D-width hb u) ++ (prefixWord hb u).map (flip))

def seed (b D : Nat) := b^D-1
def multiple (b D u : Nat) := (u+1)*seed b D
def reflected (u : Nat) := fromLow ((prefixWord hb u).map (flip))
def advance (u : Nat) := u+reflected hb u+1

include hb

theorem positive {D : Nat} (d : 0 < D) : 0 < seed b D := by
  have a := Nat.pow_le_pow_right (show 0 < b by omega) (show 1 ≤ D by omega)
  rw [Nat.pow_one] at a
  unfold seed
  omega

theorem pow_pos (i : Nat) : 0 < b^i := Nat.pow_pos (by omega)

theorem fill_val (j : Nat) : value (fill hb j) + 1 = b^j := by
  induction j with
  | zero => simp [fill,value,fromLow]
  | succ j ih =>
    have f : fill hb (j+1) = [top hb] ++ fill hb j := List.replicate_succ
    rw [f,value_append,show value [top hb] = b-1 by simp [value,fromLow,top],
        show (fill hb j).length = j by simp [fill],Nat.pow_succ]
    have a := Nat.add_mul (b-1) 1 (b^j)
    rw [show b-1+1 = b by omega,Nat.one_mul,Nat.mul_comm b] at a
    omega

omit hb in
theorem complement (w : Word b) :
    fromLow w + fromLow (w.map (flip)) + 1 = b^w.length := by
  induction w with
  | nil => simp [fromLow]
  | cons x w ih =>
    rw [List.map_cons,fromLow,fromLow,List.length_cons,Nat.pow_succ,Nat.mul_comm (b^_)]
    have a := congrArg (b * ·) ih
    simp only [Nat.mul_add,Nat.mul_one] at a
    have eq : (flip x).val + x.val + 1 = b := by unfold flip; simp; omega
    omega

theorem reverse_total (u : Nat) :
    Ordinary.rev b u + reflected hb u + 1 = b^width hb u := by
  have a := complement (prefixWord hb u)
  rw [Ordinary.reversal hb]
  simpa only [reflected,prefixWord,List.length_reverse,width,value] using a

theorem value_total (u : Nat) :
    value (prefixWord hb u) = u ∧ value (prefixWord hb u) +
      value ((prefixWord hb u).map (flip)) + 1 = b^width hb u := by
  have a := complement (digits hb u)
  constructor
  · simp only [prefixWord,value,List.reverse_reverse]
    exact (EndpointGrowth.standard_form hb u).1
  · simpa only [prefixWord,value,List.map_reverse,List.reverse_reverse,width] using a

theorem product {D : Nat} (x y : Word b) (len : x.length = y.length)
    (fit : x.length ≤ D) (sum : value x + value y + 1 = b^x.length) :
    value (x ++ (fill hb (D-x.length) ++ y)) = multiple b D (value x) := by
  have h := pow_pos hb D
  have g := congrArg (· * b^x.length) (fill_val hb (D-x.length))
  simp only [Nat.add_mul,Nat.one_mul,←Nat.pow_add,Nat.sub_add_cancel fit] at g
  rw [value_append,value_append,List.length_append,←len,
      show (fill hb (D-x.length)).length = D-x.length by simp [fill],Nat.sub_add_cancel fit]
  have e := Nat.mul_add (value x+1) (b^D-1) 1
  rw [show b^D-1+1 = b^D by omega,Nat.mul_one] at e
  rw [Nat.add_mul (value x) 1 (b^D),Nat.one_mul] at e
  unfold multiple seed
  omega

theorem leading {D u : Nat} (hd : 0 < D) : 0 < lead (pack hb D u) := by
  by_cases z : u = 0
  · obtain ⟨k,h⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hd)
    simp [pack,prefixWord,z,digits,width,fill,h,List.replicate_succ,lead,top]
    omega
  exact lead_append _ _ ((EndpointGrowth.standard_form hb u).2 (by omega))

theorem normal {D u : Nat} (fit : width hb u ≤ D) :
    value (pack hb D u) = multiple b D u := by
  have len : (prefixWord hb u).length = width hb u := List.length_reverse
  obtain ⟨c,e⟩ := value_total hb u
  unfold pack
  rw [←len,product hb _ _ (by simp) (by omega) (e.trans (by rw [len])),c]

theorem canonical {D u : Nat} (hd : 0 < D) (fit : width hb u ≤ D) :
    digits hb (multiple b D u) = (pack hb D u).reverse := by
  rw [←normal hb fit]
  exact (correct hb _ (leading hb hd)).2

theorem size {D u : Nat} (hd : 0 < D) (fit : width hb u ≤ D) :
    width hb (multiple b D u) = D+width hb u := by
  unfold width
  rw [canonical hb hd fit,List.length_reverse]
  simp only [pack,prefixWord,fill,List.length_append,List.length_reverse,List.length_map,
             List.length_replicate,width] at *
  omega

theorem reversal {D u : Nat} (hd : 0 < D) (fit : width hb u ≤ D) :
    Ordinary.rev b (multiple b D u) = multiple b D (reflected hb u) := by
  let x := ((prefixWord hb u).map (flip)).reverse
  let y := (prefixWord hb u).reverse
  have len : x.length = width hb u := by simp [x,prefixWord,width]
  have sum : value x + value y + 1 = b^x.length := by
    have h := complement (prefixWord hb u)
    simp only [x,y,value,List.reverse_reverse,List.length_reverse,List.length_map]
    omega
  have right : value x = reflected hb u := by simp [x,value,reflected]
  rw [Ordinary.reversal hb,canonical hb hd fit]
  have E : (pack hb D u).reverse = x ++ (fill hb (D-x.length) ++ y) := by
    rw [len]
    simp [pack,x,y,fill,List.reverse_replicate]
  rw [E,product hb x y (by simp [x,y]) (by omega) sum,right]

theorem addition {D u : Nat} (hd : 0 < D) (fit : width hb u ≤ D) :
    next b (multiple b D u) = multiple b D (advance hb u) := by
  rw [next,reversal hb hd fit]
  unfold multiple advance
  rw [←Nat.add_mul,show u+1+(reflected hb u+1) = u+reflected hb u+1+1 by omega]

end Maximum
