import SmallShift

/-! A sharp five-digit family for every delay at least three. -/
namespace SmallShift
open Ordinary PowerBases
set_option maxHeartbeats 3800000
variable {b m u z j : Nat}

def five (b m : Nat) := [1,0,m-1,b-2*m,m-1]
def enter (b m : Nat) := [m,b-2*m,2*m-2,b-2*m,m]
def phase (b u z : Nat) := [z,b+2*u-2*z,2*z-(4*u+1),b+2*u-2*z,z-1]

abbrev value := PowerBases.read

local macro "calc_word" : tactic =>
  `(tactic| (simp [value,five,enter,phase,PowerBases.read]
             apply Int.ofNat_inj.mp
             simp only [Int.natCast_add,Int.natCast_mul,Int.natCast_pow]
             repeat rw [Int.ofNat_sub (by omega)]
             try simp only [Int.natCast_add,Int.natCast_mul,Int.natCast_pow]
             grind -verbose))

theorem plus (hb : 1<b) (x i t : Nat) : orbit b x (i+t)=orbit b (orbit b x i) t := by
  rw [orbit_eq hb,Coded.iterate_sum,←orbit_eq hb,←orbit_eq hb]

theorem init (size : 4≤m) (large : 4*m<b) :
    let x := value b (five b m)
    0<x ∧ width b x=5 ∧ orbit b x 1=value b (enter b m) ∧
    rev b (orbit b x 1)=orbit b x 1 ∧ orbit b x 2=value b (phase b 1 (2*m+1)) := by
  have hb : 1<b := by omega
  obtain ⟨a,c,_,f⟩ := PowerCuts.canonical hb (xs:=five b m)
    (by simp [five,allowed];omega) (by simp [five])
  have g := (PowerCuts.canonical hb (xs:=enter b m)
    (by simp [enter,allowed];omega) (by simp [enter];omega)).2.2.2
  have eq : orbit b (value b (five b m)) 1=value b (enter b m) := by
    change value b (five b m)+rev b (value b (five b m))=_
    rw [f]
    calc_word
  have pal : rev b (value b (enter b m))=value b (enter b m) := by
    rw [g,show (enter b m).reverse=enter b m by simp [enter]]
  refine ⟨a,c,eq,eq.symm ▸ pal,?_⟩
  rw [show 2=1+1 by decide,plus hb,eq]
  change value b (enter b m)+rev b (value b (enter b m))=_
  rw [pal]
  calc_word

theorem addPhase (hi : 0<u) (lo : 4*u+1≤z) (fit : 2*z≤b+1) :
    orbit b (value b (phase b u z)) 1=
      value b (phase b u z)+value b (phase b u z).reverse := by
  have hb : 1<b := by omega
  exact congrArg (value b (phase b u z)+·) (PowerCuts.canonical hb (xs:=phase b u z)
    (by simp [allowed,phase];omega) (by simp [phase];omega)).2.2.2

theorem sweep (hi : 0<u) (lo : 4*u+1≤z)
    (endZ : 2*(z*2^j)=b+1) (endU : 4*(u*2^j)=m) :
    orbit b (value b (phase b u z)) (j+1)=b*value b (five b m) := by
  induction j generalizing u z with
  | zero =>
    simp only [Nat.pow_zero,Nat.mul_one] at endZ endU
    rw [addPhase hi lo (by omega),←endU,show b=2*z-1 by omega]
    calc_word
  | succ j ih =>
    rw [Nat.pow_succ] at endZ endU
    have dz : 2*((2*z)*2^j)=b+1 := by rw [←endZ];ac_rfl
    have du : 4*((2*u)*2^j)=m := by rw [←endU];ac_rfl
    have fit : 4*z≤b+1 := by
      have g := Nat.mul_le_mul_left (2*z) (show 1≤2^j from Nat.two_pow_pos _)
      rw [Nat.mul_one] at g
      omega
    have step : orbit b (value b (phase b u z)) 1=value b (phase b (2*u) (2*z)) := by
      rw [addPhase hi lo (by omega)]
      calc_word
    rw [Nat.add_comm (j+1) 1,plus (by omega : 1<b),step]
    exact ih (by omega) (by omega) dz du

theorem attain (j : Nat) :
    let m := 2^(j+2)
    let b := m*m+m/2-1
    let x := value b (five b m)
    1<b ∧ 0<x ∧ width b x=5 ∧ rev b x≠x ∧
      rev b (orbit b x 1)=orbit b x 1 ∧ orbit b x (j+3)=b*x := by
  let m := 2^(j+2)
  let b := m*m+m/2-1
  have eq : m=4*2^j := by unfold m;rw [Nat.pow_add];grind -verbose
  have sz : 4≤m := by have := Nat.two_pow_pos j;omega
  have large : 4*m<b := by
    have h := Nat.mul_le_mul_right m sz
    unfold b;omega
  have hb : 1<b := by omega
  obtain ⟨pos,width,_,pal,e⟩ := init sz large
  have g : m/2=2*2^j := by omega
  have z : 2*((2*m+1)*2^j)=b+1 := by
    unfold b
    rw [Nat.sub_add_cancel (by omega),g]
    grind -verbose
  have u : 4*(1*2^j)=m := by omega
  have hit : orbit b (value b (five b m)) (j+3)=b*value b (five b m) := by
    rw [show j+3=2+(j+1) by omega,plus hb,e]
    exact sweep (by decide) (by omega : 4*1+1≤2*m+1) z u
  refine ⟨hb,pos,width,?_,pal,hit⟩
  intro sy
  have f := (PalShift.criterion hb pos hit).mp sy
  rw [show j+3=j+2+1 by omega,Nat.pow_succ] at f
  change b=m*2 at f
  omega

#print axioms attain
end SmallShift
