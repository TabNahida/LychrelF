import SixMinimum

/-! Shifts with a nonzero final digit. The eight-place construction
allows a middle run of arbitrary length. -/
namespace SmallShift.Long
open Ordinary PowerBases PowerCuts
set_option maxHeartbeats 5500000
set_option maxRecDepth 3000
variable {b q n v z j : Nat} {hb : 1<b}

def both (b n h i j k l s t u : Nat) : List Nat :=
  [h,i,j,k] ++ RadixShift.run b n ++ [l,s,t,u]

theorem expand (hb : 1<b) (n h i j k l s t u : Nat) :
    num b (both b n h i j k l s t u) =
      (num b [h,i,j,k]*(b:Int)^n+((b:Int)^n-1))*(b:Int)^4+num b [l,s,t,u] := by
  rw [both,cat,cat,maxValue hb]
  simp [RadixShift.run]

theorem flip (b n h i j k l s t u : Nat) :
    (both b n h i j k l s t u).reverse=both b n u t s l k j i h := by
  simp [both,RadixShift.run]

theorem good (hb : 1<b) (n h i j k l s t u : Nat) :
    allowed b (both b n h i j k l s t u) ↔
      h<b ∧ i<b ∧ j<b ∧ k<b ∧ l<b ∧ s<b ∧ t<b ∧ u<b := by
  rw [both,joint,joint]
  simp only [validRun hb, and_true]
  simp [allowed,and_assoc]

theorem head (b n h i j k l s t u : Nat) :
    (both b n h i j k l s t u).head?.getD 0=h := rfl

theorem different {h i j k l s t u : Nat} (ne : h≠u ∨ i≠t) :
    both b n h i j k l s t u ≠ (both b n h i j k l s t u).reverse := by
  rw [flip]
  intro w
  have a := congrArg (fun xs => xs.head?.getD 0) w
  have c := congrArg (fun xs => xs.tail.head?.getD 0) w
  change h=u at a
  change i=t at c
  omega

def start (b q n : Nat) :=
  both b n 1 1 (q-1) (b-q-1) (b-2) (b-2) (b-q) q
def after (b q n : Nat) :=
  both b n (q+1) (b-q+2) (q-2) (b-q-2) (b-q-2) (q-3) (b-q+1) (q+1)
def body (b z v n : Nat) :=
  both b n z (b-v) (v-1) (b-z) (b-z-1) (v-1) (b-v) (z-1)

theorem shiftOne {u w : List Nat} (hb : 1<b) (ok : allowed b u)
    (lead : 0<u.head?.getD 0) (diff : u≠u.reverse)
    (sum : num b u + num b u.reverse=(b:Int)*num b w) :
    segment hb (value b u) 1 (b*value b w) := by
  rw [←Visit.appendZero b w]
  apply bridge hb ok lead diff
  rw [sum]
  simp [num,Visit.appendZero,Visit.val] <;> grind [Visit.appendZero, Visit.val]

local macro "run_sum" : tactic =>
  `(tactic| (try simp only [start,after,body,flip,expand (by omega)]
             simp only [num,PowerBases.read,
      List.length_cons,List.length_nil]
             try simp only [Int.natCast_add,Int.natCast_mul,Int.natCast_pow]
             repeat rw [Int.ofNat_sub (by omega)]
             try simp only [Int.natCast_add,Int.natCast_mul,Int.natCast_pow]
             grind -verbose))

theorem opening (hb : 1<b) (lo : 6≤q) (hi : 2*q≤b) (n : Nat) :
    segment hb (value b (start b q n)) 1 (value b (after b q n)) := by
  apply bridge
  · rw [start,good hb];omega
  · rw [start,head];omega
  · apply different;omega
  run_sum

theorem second (hb : 1<b) (lo : 6≤q) (hi : 2*q+4≤b) (n : Nat) :
    segment hb (value b (after b q n)) 1
      (value b (body b (2*q+3) (2*q-3) n)) := by
  apply bridge
  · rw [after,good hb];omega
  · rw [after,head];omega
  · apply different;omega
  run_sum

theorem advance (hb : 1<b) (lo : 1≤v) (lt : v<z) (hi : 4*z≤b+1) (n : Nat) :
    segment hb (value b (body b z v n)) 1
      (value b (body b (2*z) (2*v) n)) := by
  apply bridge
  · rw [body,good hb];omega
  · rw [body,head];omega
  · apply different;omega
  run_sum

theorem finish (hb : 1<b) (lo : 1≤v) (lt : v<z)
    (eq : 2*z=b+1) (endq : q+2*v=2*z) (n : Nat) :
    segment hb (value b (body b z v n)) 1 (b*value b (start b q n)) := by
  apply shiftOne
  · rw [body,good hb];omega
  · rw [body,head];omega
  · apply different;omega
  rw [show q=2*z-2*v by omega, show b=2*z-1 by omega]
  simp only [start,body,flip,expand (show 1<2*z-1 by omega)]
  run_sum

theorem tiny (n : Nat) (hb : 1<14) :
    segment hb (value 14 (start 14 6 n)) 2 (14*value 14 (start 14 6 n)) := by
  refine (opening hb (q:=6) (by decide) (by decide) n).join (j:=1) ?_
  apply shiftOne
  · rw [after,good hb];omega
  · rw [after,head];omega
  · apply different;omega
  run_sum

theorem wind (hb : 1<b) (lo : 1≤v) (lt : v<z)
    (eq : 2*(z*2^j)=b+1) (endq : q+2*(v*2^j)=2*(z*2^j)) (n : Nat) :
    segment hb (value b (body b z v n)) (j+1) (b*value b (start b q n)) := by
  induction j generalizing z v with
  | zero =>
    simp only [Nat.pow_zero,Nat.mul_one] at eq endq
    exact finish hb lo lt eq endq n
  | succ j ih =>
    rw [Nat.pow_succ] at eq endq
    rw [show z*(2^j*2)=2*z*2^j by ac_rfl] at eq endq
    rw [show v*(2^j*2)=2*v*2^j by ac_rfl] at endq
    have fit : 4*z≤b+1 := by
      have l := Nat.mul_le_mul_left (2*z) (show 1≤2^j from Nat.two_pow_pos _)
      rw [Nat.mul_one] at l
      omega
    rw [Nat.add_comm (j+1) 1]
    exact (advance hb lo lt fit n).join (ih (by omega) (by omega) eq endq)

theorem result (hb : 1<b) (lo : 6≤q)
    (eq : 2*((2*q+3)*2^j)=b+1) (e : 12*2^j=q) (n : Nat) :
    segment hb (value b (start b q n)) (j+3) (b*value b (start b q n)) := by
  have high : 2*q+4≤b := by
    have l := Nat.mul_le_mul_left (2*q+3) (show 1≤2^j from Nat.two_pow_pos _)
    rw [Nat.mul_one] at l
    omega
  have g : q+2*((2*q-3)*2^j)=2*((2*q+3)*2^j) := by
    rw [show 2*q+3=2*q-3+6 by omega,Nat.add_mul]
    omega
  rw [show j+3=1+(1+(j+1)) by omega]
  exact (opening hb lo (by omega) n).join ((second hb lo high n).join
    (wind hb (by omega) (by omega) eq g n))

#print axioms result
end SmallShift.Long
