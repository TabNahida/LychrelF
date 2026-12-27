import LongShift

/-! The missing seven-digit width in the same base. -/
namespace SmallShift.Seven
open Ordinary PowerBases PowerCuts
set_option maxHeartbeats 5400000
variable {b q z v j : Nat}

def start (b q : Nat) :=
  [1,0,q-1,b-2*q,2*q-2,b-2*q,q]
def after (b q : Nat) :=
  [q+1,b-2*q,3*q-2,b-4*q,3*q-3,b-2*q,q+1]
def body (b z v : Nat) :=
  [z,b-(z+v),z+2*v-1,b-2*(z+v),z+2*v-1,b-(z+v),z-1]
def last (z v : Nat) :=
  [z,z-v,2*v-z-1,2*(z-v)-1,2*v-z,z-v-1,z-1]

local macro "sevens" : tactic =>
  `(tactic| (simp [start,after,body,last,num,PowerBases.read]
             try simp only [Int.natCast_add,Int.natCast_mul,Int.natCast_pow]
             repeat rw [Int.ofNat_sub (by omega)]
             try simp only [Int.natCast_add,Int.natCast_mul,Int.natCast_pow]
             grind -verbose))

theorem init (hb : 1<b) (lo : 6≤q) (hi : 4*q≤b) :
    segment hb (value b (start b q)) 1 (value b (after b q)) := by
  apply bridge
  · simp [start,allowed];omega
  · simp [start]
  · simp [start];omega
  sevens

theorem second (hb : 1<b) (lo : 12≤q) (hi : 8*q≤b) :
    segment hb (value b (after b q)) 1
      (value b (body b (2*q+3) (2*q-3))) := by
  apply bridge
  · simp [after,allowed];omega
  · simp [after]
  · simp [after];omega
  sevens

theorem advance (hb : 1<b) (lo : z+2<2*v) (lt : v<z) (hi : 8*z≤b+1) :
    segment hb (value b (body b z v)) 1 (value b (body b (2*z) (2*v))) := by
  apply bridge
  · simp [body,allowed];omega
  · simp [body];omega
  · simp [body];omega
  sevens

theorem enter (hb : 1<b) (lo : z+2<2*v) (lt : v<z) (eq : 4*z=b+1) :
    segment hb (value b (body b z v)) 1 (value b (last (2*z) (2*v))) := by
  apply bridge
  · simp [body,allowed];omega
  · simp [body];omega
  · simp [body];omega
  rw [show b=4*z-1 by omega]
  sevens

theorem final (hb : 1<b) (lo : z+2<2*v) (lt : v<z) (eq : 2*z=b+1) :
    segment hb (value b (last z v)) 1 (b*value b (start b (2*(z-v)))) := by
  apply Long.shiftOne
  · simp [last,allowed];omega
  · simp [last];omega
  · simp [last];omega
  rw [show b=2*z-1 by omega]
  sevens

theorem wind (hb : 1<b) (lo : z+2<2*v) (lt : v<z)
    (eq : 4*(z*2^j)=b+1) (endq : q+4*(v*2^j)=4*(z*2^j)) :
    segment hb (value b (body b z v)) (j+2) (b*value b (start b q)) := by
  induction j generalizing z v with
  | zero =>
    simp only [Nat.pow_zero,Nat.mul_one] at eq endq
    rw [show q=2*(2*z-2*v) by omega]
    exact (enter hb lo lt eq).join (final (z:=2*z) (v:=2*v) hb (by omega) (by omega) (by omega))
  | succ j ih =>
    rw [Nat.pow_succ] at eq endq
    rw [show z*(2^j*2)=2*z*2^j by ac_rfl] at eq endq
    rw [show v*(2^j*2)=2*v*2^j by ac_rfl] at endq
    have fit : 8*z≤b+1 := by
      have l := Nat.mul_le_mul_left (2*z) (show 1≤2^j from Nat.two_pow_pos _)
      rw [Nat.mul_one] at l
      omega
    rw [show j+1+2=1+(j+2) by omega]
    exact (advance hb lo lt fit).join (ih (by omega) (by omega) eq endq)

theorem two (hb : 1<14) :
    segment hb (value 14 (start 14 6)) 2 (14*value 14 (start 14 6)) := by
  unfold segment
  simp only [← orbit_eq hb]
  constructor
  · decide +kernel
  · intro i h
    rcases (show i=0 ∨ i=1 by omega) with rfl|rfl <;> decide +kernel

theorem three (hb : 1<53) :
    segment hb (value 53 (start 53 12)) 3 (53*value 53 (start 53 12)) := by
  unfold segment
  simp only [← orbit_eq hb]
  constructor
  · decide +kernel
  · intro i h
    rcases (show i=0 ∨ i=1 ∨ i=2 by omega) with rfl|rfl|rfl <;> decide +kernel

theorem result (hb : 1<b) (lo : 12≤q)
    (eq : 2*((2*q+3)*2^j)=b+1) (e : 12*2^j=q) :
    segment hb (value b (start b q)) (j+3) (b*value b (start b q)) := by
  cases j with
  | zero =>
    simp at eq e
    subst q
    have : b=53 := by omega
    subst b
    exact three hb
  | succ j =>
    rw [Nat.pow_succ] at eq e
    rw [show (2*q+3)*(2^j*2)=2*((2*q+3)*2^j) by ac_rfl] at eq
    have size : 4*((2*q+3)*2^j)=b+1 := by omega
    have high : 8*q≤b := by
      have l := Nat.mul_le_mul_left (2*q+3) (show 1≤2^j from Nat.two_pow_pos _)
      rw [Nat.mul_one] at l
      omega
    have g : q+4*((2*q-3)*2^j)=4*((2*q+3)*2^j) := by
      rw [show 2*q+3=2*q-3+6 by omega,Nat.add_mul]
      omega
    rw [show j+1+3=1+(1+(j+2)) by omega]
    exact (init (q:=q) hb (by omega) (by omega)).join
      ((second hb lo high).join (wind hb (by omega) (by omega) size g))

#print axioms result
end SmallShift.Seven
