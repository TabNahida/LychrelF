import OneMask

/-! Recover the multiplier carries from an arbitrary solution. Adjacent
columns have a common pair sum. Its residue is the same carry at the
two reflected positions. -/
namespace OneShift
open Coded Middle
set_option maxHeartbeats 2200000
variable {b x i d : Nat} {hb : 1<b}

structure Product (hb : 1<b) (x d : Nat) : Prop where
  radix : 2<b
  pos : 0<x
  size : width hb x=d
  rev : Ordinary.rev b x=(b-1)*x

namespace Product

def mc (hb : 1<b) (x : Nat) : Nat → Nat
  | 0 => 0
  | i+1 => ((b-1)*low hb x i+mc hb x i)/b

theorem bounded (hb : 1<b) (x i : Nat) : mc hb x i≤b-2 := by
  induction i with
  | zero => exact Nat.zero_le _
  | succ i ih =>
    have t := small hb (digits hb x) i
    change low hb x i<b at t
    have v := Nat.mul_le_mul_left (b-1) (show low hb x i≤b-1 by omega)
    rw [mc]
    have z : ((b-1)*low hb x i+mc hb x i)/b < b-1 := by
      apply (Nat.div_lt_iff_lt_mul (show 0<b by omega)).mpr
      have u : (b-1)*b=(b-1)*(b-1)+(b-1) := by
        rw [←Nat.mul_succ,show (b-1).succ=b by omega]
      omega
    omega

variable (h : Product hb x d)
include h

theorem nonempty : 0<d := by
  apply Decidable.byContradiction
  intro hn
  have e := leading hb h.pos
  have l : digits hb x=[] := List.eq_nil_of_length_eq_zero (h.size.trans (by omega))
  simp [high,l,atPos] at e

theorem trails (i : Nat) :
    (b-1)*fromLow ((digits hb x).drop i) + mc hb x i =
      fromLow ((digits hb x).reverse.drop i) := by
  induction i with
  | zero =>
    simp only [List.drop_zero,mc,Nat.add_zero,(EndpointGrowth.standard_form hb x).1]
    exact h.rev.symm.trans (Ordinary.reversal hb x)
  | succ i ih =>
    rw [Middle.split _ i,Middle.split _ i,Nat.mul_add,Nat.mul_left_comm (b-1) b] at ih
    have z := congrArg (· /b) (show
        ((b-1)*low hb x i+mc hb x i) + b*((b-1)*fromLow ((digits hb x).drop (i+1))) =
        atPos (digits hb x).reverse i+b*fromLow ((digits hb x).reverse.drop (i+1)) by
      unfold low; omega)
    simp only [Nat.add_mul_div_left _ _ (show 0<b by omega),
      Nat.div_eq_of_lt (small hb (digits hb x).reverse _),Nat.zero_add] at z
    rw [Nat.add_comm,mc]
    exact z

theorem endZero (hi : d≤i) : mc hb x i=0 := by
  have z := h.trails i
  have p : (digits hb x).length≤i := by rw [show (digits hb x).length=d from h.size]; exact hi
  simp [List.drop_eq_nil_of_le p,List.drop_eq_nil_of_le
    (show (digits hb x).reverse.length≤i by simpa using p),fromLow] at z
  exact z

theorem column (i : Nat) :
    b*low hb x i+mc hb x i=pair hb x i+b*mc hb x (i+1) := by
  have a := h.trails i
  have z := congrArg (b*·) (h.trails (i+1))
  rw [Middle.split _ i,Middle.split _ i,Nat.mul_add,Nat.mul_left_comm (b-1) b] at a
  rw [Nat.mul_add] at z
  have k : b*low hb x i=(b-1)*low hb x i+low hb x i := by
    rw [←Nat.succ_mul,show (b-1).succ=b by omega]
  rw [k]
  unfold pair low high at *
  omega

theorem residue (i : Nat) : mc hb x i=pair hb x i%b := by
  have h' := congrArg (· %b) (h.column i)
  rw [Nat.add_comm (b*_)] at h'
  have t := bounded hb x i
  simpa only [Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt (show mc hb x i<b by omega)] using h'

theorem reflect (hi : i<d) :
    high hb x i=low hb x (d-1-i) ∧ pair hb x i=pair hb x (d-1-i) := by
  have l : (digits hb x).length=d := h.size
  have g := reflected (digits hb x) (j:=i) (by omega)
  have f := reflected (digits hb x) (j:=d-1-i) (by omega)
  rw [l] at g f
  rw [show d-1-(d-1-i)=i by omega] at f
  unfold pair high low
  exact ⟨g,by rw [g,f,Nat.add_comm]⟩

def pad (hb : 1<b) (x i : Nat) := mc hb x (i-2)

theorem sym (hi : i≤d+3) : pad hb x i=pad hb x (d+3-i) := by
  unfold pad
  by_cases u : i≤1
  · rw [show i-2=0 by omega,mc,h.endZero (by omega)]
  by_cases v : d+2≤i
  · rw [show d+3-i-2=0 by omega,mc,h.endZero (by omega)]
  rw [h.residue,h.residue,(h.reflect (i:=i-2) (by omega)).2,
    show d-1-(i-2)=d+3-i-2 by omega]

def light (hb : 1<b) (x i : Nat) := pair hb x i/b

omit h in
theorem lightBit (hb : 1<b) (x i : Nat) : light hb x i≤1 := by
  have l := small hb (digits hb x) i
  have r := small hb (digits hb x).reverse i
  have z : pair hb x i/b<2 := by
    apply (Nat.div_lt_iff_lt_mul (by omega : 0<b)).mpr
    unfold pair high low
    omega
  exact Nat.le_of_lt_succ z

theorem read (i : Nat) : low hb x i=pad hb x (i+3)+light hb x i := by
  have q := h.column i
  have z := Nat.mod_add_div (pair hb x i) b
  rw [←h.residue] at z
  have t : b*low hb x i=b*(mc hb x (i+1)+pair hb x i/b) := by
    rw [Nat.mul_add]
    omega
  exact Nat.eq_of_mul_eq_mul_left (by omega : 0<b) t

theorem recurrence (hi : i<d) :
    pad hb x (i+1)+pad hb x (i+3)=pad hb x (i+2)+(b-2)*light hb x i := by
  have z := Nat.mod_add_div (pair hb x i) b
  rw [←h.residue] at z
  change pad hb x (i+2)+b*light hb x i=low hb x i + high hb x i at z
  rw [(h.reflect hi).1,h.read,h.read,show d-1-i+3=d+3-(i+1) by omega,←h.sym (by omega),
    show light hb x (d-1-i)=light hb x i by unfold light; rw [←(h.reflect hi).2]] at z
  have r : b*light hb x i=(b-2)*light hb x i+2*light hb x i := by
    rw [←Nat.add_mul,Nat.sub_add_cancel (Nat.le_of_lt h.radix)]
  omega

theorem ends : pad hb x 3=b-2 ∧ 4≤d := by
  have p := h.nonempty
  have u : pad hb x 1=0 := rfl
  have v : pad hb x 2=0 := rfl
  have lead := leading hb h.pos
  rw [(h.reflect p).1,h.read,show d-1-0+3=d+3-1 by omega,←h.sym (by omega),u] at lead
  have z := lightBit hb x (d-1-0)
  have w : light hb x 0=1 := by
    have e : light hb x 0=light hb x (d-1-0) := by unfold light; rw [(h.reflect p).2]
    omega
  have r := h.recurrence p
  change pad hb x 1+pad hb x 3=pad hb x 2+(b-2)*light hb x 0 at r
  rw [u,v,w,Nat.mul_one,Nat.zero_add,Nat.zero_add] at r
  have base := h.radix
  have e : 2<d := by
    apply Decidable.byContradiction
    intro f
    have m : mc hb x 1=0 := by
      by_cases t : d=2
      · have a : pad hb x 3=pad hb x 2 := by rw [h.sym (i:=3) (by omega),t]
        exact a.trans v
      exact h.endZero (by omega)
    change mc hb x 1=b-2 at r
    omega
  have g := h.recurrence (i:=1) (by omega)
  change pad hb x 2+pad hb x 4=pad hb x 3+(b-2)*light hb x 1 at g
  rw [v,r] at g
  have m := h.sym (i:=4) (by omega)
  by_cases a : d=3
  · rw [a] at m
    change pad hb x 4=pad hb x 2 at m
    omega
  exact ⟨r,by omega⟩

end Product
end OneShift
