import SwitchCount
import PowerBases

/-! Length five for the long symbol in every power-of-two base. -/
namespace SwitchPowers
open Coded SwitchLayer SwitchStep SwitchRead SwitchOrbits SwitchCount
open RunShell (PairBlock)
open PowerBases (allowed read_word read_reverse asWord)
set_option maxHeartbeats 2500000
variable {b t h : Nat}

def endpoints (b : Nat) : PairBlock := ⟨2,1,b,0⟩
def moving (b t : Nat) : PairBlock := ⟨2,1,t*b+t,(t-1)*b+t⟩

def Safe (b : Nat) (p : PairBlock) := p.ok b ∧ p.outer b

theorem bound {d : Nat} (ht : t < b) (hd : d < b) : t*b+d < b^2 := by
  have h := Nat.mul_le_mul_right b ht
  rw [Nat.succ_mul] at h
  rw [Nat.pow_two]
  omega

theorem reverse_two (hb : 1 < b) {d : Nat} (ht : t < b) (hd : d < b) :
    RunCertificate.fixedReverse b 1 2 (t*b+d) = d*b+t := by
  have ok : allowed b [t,d] := by simp [allowed,ht,hd]
  have z := RunCertificate.fixed_correct hb (d:=1) (w:=2) (by decide) (asWord hb [t,d])
    (by simp [asWord])
  rw [read_word hb ok,read_reverse hb ok] at z
  simpa [PowerBases.read] using z

theorem fixed_safe (hb : 1 < b) : Safe b (endpoints b) ∧
    (endpoints b).rx b = 1 ∧ (endpoints b).ry b = 0 := by
  have h0 : 0 < b := by omega
  have h := bound hb h0
  have u := reverse_two hb hb h0
  have v := reverse_two hb h0 h0
  simp only [Nat.one_mul,Nat.zero_mul,Nat.add_zero,Nat.zero_add] at h u v
  simp [Safe,PairBlock.ok,PairBlock.outer,PairBlock.rx,PairBlock.ry,endpoints,u,v,h]
  omega

theorem moving_safe (hb : 1 < b) (ht : 0 < t) (lt : t < b) :
    Safe b (moving b t) ∧ (moving b t).rx b = t*b+t ∧
    (moving b t).ry b = t*b+(t-1) := by
  have d : t-1 < b := by omega
  have h := Nat.le_mul_of_pos_left b ht
  simp [Safe,PairBlock.ok,PairBlock.outer,PairBlock.rx,PairBlock.ry,moving,
    bound lt lt,bound d lt,reverse_two hb lt lt,reverse_two hb d lt]
  omega

def Border (b : Nat) (x y : PairBlock) (a : Nat) (c : Bool) :=
  x.w = y.w ∧ x.x+x.ry b+1 = a*(y.x+bit c) ∧ x.y+x.rx b = y.y+b^x.w*bit c

theorem start_border (hb : 1 < b) : Border b (endpoints b) (moving b 1) 1 false := by
  obtain ⟨_,u,v⟩ := fixed_safe hb
  rw [Border,u,v]
  simp [endpoints,moving,bit]

theorem double_border (hb : 1 < b) (ht : 0 < t) (lt : t < b) :
    Border b (moving b t) (moving b (2*t)) 1 false := by
  obtain ⟨_,u,v⟩ := moving_safe hb ht lt
  rw [Border,u,v]
  have minus := Nat.sub_add_cancel (show 1 ≤ t by omega)
  have twice := Nat.sub_add_cancel (show 1 ≤ 2*t by omega)
  have x := congrArg (·*b) minus
  have y := congrArg (·*b) twice
  simp only [moving,bit,Bool.false_eq_true,ite_false]
  exact ⟨trivial,by grind,by grind⟩

theorem end_border (hb : 1 < b) (ht : 0 < t) (eq : b = 2*t) :
    Border b (moving b t) (endpoints b) b true := by
  obtain ⟨_,u,v⟩ := moving_safe hb ht (by omega)
  rw [Border,u,v]
  have e := Nat.sub_add_cancel (show 1 ≤ t by omega)
  have h := congrArg (·*b) e
  have e2 := congrArg (·*b) eq
  simp only [moving,endpoints,bit,ite_true,Nat.pow_two]
  exact ⟨trivial,by grind,by grind⟩

def form (hb : 1 < b) (p : PairBlock) (ds : List Nat) (c long : Bool) : Row b :=
  ⟨p,asWord hb ds,c,long⟩

def low (hb : 1 < b) := form hb (endpoints b) [b-1,b-1,b-2,b-1] true false
def even (hb : 1 < b) (t : Nat) := form hb (moving b t) [b-t,b-1-t,b-1-t,b-1-t] false false
def high (hb : 1 < b) := form hb (endpoints b) [b-1,b-1,b-2,b-1,0] true true
def odd (hb : 1 < b) (t : Nat) :=
  form hb (moving b t) [0,b-t,b-1-2*t,b-1-t,b-1] false true
def last (hb : 1 < b) (t : Nat) :=
  form hb (moving b t) [0,t-1,b-1,t-1,b-1] false true

theorem valid_step (hb : 1 < b) {x y : PairBlock} {u v : List Nat} {c d i j : Bool}
    (shape : u.length = (if i then 5 else 4) ∧ v.length = (if j then 5 else 4))
    (hu : allowed b u) (hv : allowed b v) (ok : Safe b x)
    (out : Border b x y (if i == j then 1 else b) d)
    (eq : PowerBases.read b u + PowerBases.read b u.reverse +
      (if j && !i then b else 1)*bit d*b^u.length + 1 =
      (if i && !j then b else 1)*PowerBases.read b v + b^u.length +
      (if i && !j then b else 1)*bit (!d)) :
    (form hb x u c i).ok ∧ (form hb x u c i).next (form hb y v d j) := by
  refine ⟨ok,out.1,?_,?_,?_,?_,?_⟩
  · simp only [form,Center.width,asWord,List.length_map,shape.1,shape.2]
    cases i <;> cases j <;> rfl
  · cases i <;> cases j <;> simp [form,Row.up,Row.low,down,Center.factor]
  · constructor
    · simp only [form,Row.up,Row.low,down,asWord,List.length_map,shape.1,shape.2]
      cases i <;> cases j <;> simp [Nat.pow_succ,Nat.mul_comm]
    · simp only [form,Row.up,Row.low,down,mirrorSum,read_word hb hu,read_reverse hb hu,
        read_word hb hv,show (asWord hb u).length = u.length by simp [asWord]]
      exact eq
  · have z := out.2.1
    cases i <;> cases j <;> simpa [form,Row.gain,Row.low,Row.up,down] using z
  · exact out.2.2

local macro "core_equation" : tactic =>
  `(tactic| (simp [PowerBases.read,bit]
             apply Int.ofNat_inj.mp
             simp only [Int.natCast_add,Int.natCast_mul,Int.natCast_pow]
             repeat rw [Int.ofNat_sub (by omega)]
             try simp only [Int.natCast_add,Int.natCast_mul]
             grind))

variable (hb : 1 < b)

def Link (x y : Row b) := x.ok ∧ x.next y

theorem low_even : Link (low hb) (even hb 1) := by
  apply valid_step hb (by simp) (by simp [allowed]; omega)
    (by simp [allowed]; omega) (fixed_safe hb).1 (start_border hb)
  core_equation

theorem even_double (ht : 0 < t) (lt : 2*t < b) :
    Link (even hb t) (even hb (2*t)) := by
  apply valid_step hb (by simp) (by simp [allowed]; omega)
    (by simp [allowed]; omega) (moving_safe hb ht (by omega)).1 (double_border hb ht (by omega))
  core_equation

theorem even_high (ht : 0 < t) (eq : b = 2*t) : Link (even hb t) (high hb) := by
  apply valid_step hb (by simp) (by simp [allowed]; omega)
    (by simp [allowed]; omega) (moving_safe hb ht (by omega)).1 (end_border hb ht eq)
  subst b
  core_equation

theorem high_odd (lt : 2 < b) : Link (high hb) (odd hb 1) := by
  apply valid_step hb (by simp) (by simp [allowed]; omega)
    (by simp [allowed]; omega) (fixed_safe hb).1 (start_border hb)
  core_equation

theorem high_last (eq : b = 2) : Link (high hb) (last hb 1) := by
  subst b
  exact ⟨show (high (b:=2) (by decide)).ok by decide,
    show (high (b:=2) (by decide)).next (last (by decide) 1) by decide⟩

theorem odd_double (ht : 0 < t) (lt : 4*t < b) : Link (odd hb t) (odd hb (2*t)) := by
  apply valid_step hb (by simp) (by simp [allowed]; omega)
    (by simp [allowed]; omega) (moving_safe hb ht (by omega)).1 (double_border hb ht (by omega))
  core_equation

theorem odd_last (ht : 0 < t) (eq : b = 4*t) : Link (odd hb t) (last hb (2*t)) := by
  apply valid_step hb (by simp) (by simp [allowed]; omega)
    (by simp [allowed]; omega) (moving_safe hb ht (by omega)).1 (double_border hb ht (by omega))
  subst b
  core_equation

theorem last_low (ht : 0 < t) (eq : b = 2*t) : Link (last hb t) (low hb) := by
  apply valid_step hb (by simp) (by simp [allowed]; omega)
    (by simp [allowed]; omega) (moving_safe hb ht (by omega)).1 (end_border hb ht eq)
  subst b
  core_equation

def phase (r i : Nat) : Row b :=
  if i = 0 then low hb else
  if i < r+2 then even hb (2^(i-1)) else
  if i = r+2 then high hb else
  if i = 2*r+3 then last hb (2^r) else odd hb (2^(i-(r+3)))

variable {r : Nat}

theorem link (eq : b = 2^(r+1)) (i : Nat) (lt : i < 2*r+4) :
    Link (phase hb r i) (phase hb r ((i+1)%(2*r+4))) := by
  have end_eq : b = 2*2^r := by rw [eq,Nat.pow_succ,Nat.mul_comm]
  by_cases lastStep : i = 2*r+3
  · subst i
    rw [Nat.mod_self,phase,phase]
    simpa only [ite_eq_right (show 2*r+3 ≠ 0 by omega),
      ite_eq_right (show ¬ 2*r+3 < r+2 by omega),
      ite_eq_right (show 2*r+3 ≠ r+2 by omega),ite_true] using
        last_low hb (Nat.two_pow_pos r) end_eq
  rw [Nat.mod_eq_of_lt (by omega)]
  by_cases start : i = 0
  · subst i
    simpa [phase,show 1 < r+2 by omega] using low_even hb
  by_cases e : i < r+1
  · have shift : 2^i = 2*2^(i-1) := by
      rw [Nat.mul_comm,← Nat.pow_succ,show (i-1).succ=i by omega]
    have small : 2*2^(i-1) < b := by rw [← shift,eq]; exact Nat.pow_lt_pow_right (by decide) e
    simpa only [phase,ite_eq_right start,ite_eq_right (show i+1 ≠ 0 by omega),
      ite_eq_left (show i < r+2 by omega),ite_eq_left (show i+1 < r+2 by omega),
      Nat.add_sub_cancel,shift] using even_double hb (Nat.two_pow_pos _) small
  by_cases j : i = r+1
  · subst i
    simpa [phase] using even_high hb (Nat.two_pow_pos r) end_eq
  by_cases middle : i = r+2
  · subst i
    by_cases z : r = 0
    · subst r
      simpa [phase] using high_last hb end_eq
    · have small : 2 < b := by
        rw [eq]
        exact Nat.pow_lt_pow_right (show 1 < 2 by decide) (show 1 < r+1 by omega)
      simpa [phase,show ¬ r = 2*r by omega] using high_odd hb small
  have a : 2^(i-(r+3)+2) = 4*2^(i-(r+3)) := by rw [Nat.pow_add,Nat.mul_comm]
  have id : phase hb r i = odd hb (2^(i-(r+3))) := by
    rw [phase,ite_eq_right start,ite_eq_right (by omega),ite_eq_right middle,ite_eq_right lastStep]
  rw [id,phase,ite_eq_right (by omega),ite_eq_right (by omega),ite_eq_right (by omega)]
  by_cases penult : i+1 = 2*r+3
  · have ht : 2^r = 2*2^(i-(r+3)) := by
      rw [Nat.mul_comm,← Nat.pow_succ,show (i-(r+3)).succ=r by omega]
    rw [ite_eq_left penult,ht]
    exact odd_last hb (Nat.two_pow_pos _) (by rw [← a,eq,show i-(r+3)+2=r+1 by omega])
  · rw [ite_eq_right penult,show i+1-(r+3)=i-(r+3)+1 by omega,Nat.pow_succ,Nat.mul_comm _ 2]
    apply odd_double hb (Nat.two_pow_pos _)
    rw [← a,eq]
    exact Nat.pow_lt_pow_right (by decide) (by omega)

def cycle (r i : Nat) : Row b := phase hb r (i%(2*r+4))

theorem good (eq : b = 2^(r+1)) : Good (cycle hb r) := by
  intro i
  rw [cycle,cycle,← Nat.mod_add_mod i (2*r+4) 1]
  exact link hb eq _ (Nat.mod_lt _ (by omega))

theorem every (eq : b = 2^(r+1)) (x : List Bool) :
    Lychrel hb ((low hb).num hb x) := by
  have z : cycle hb r 0 = low hb := by simp [cycle,phase]
  rw [← z]
  exact avoid hb (good hb eq) x

theorem many (eq : b = 2^(r+1)) (D : Nat) (room : 8 ≤ D) :
    Many hb D (ways 5 ((D-8)/2)) := by
  have a : depth (cycle hb r 0) = 8 ∧ (cycle hb r 0).mid.width = 5 := by
    simp [cycle,phase,depth,low,form,endpoints,asWord,Center.width]
  rw [← a.2]
  exact SwitchCount.many hb (good hb eq) (by rw [a.2];decide) (by rw [a.1]; omega)

theorem digits200 (eq : b = 2^(r+1)) :
    Many hb 200 267347509271 := by
  have c : ways 5 96 = 267347509271 := by decide +kernel
  rw [← c]
  exact many hb eq 200 (by decide)

#print axioms every
#print axioms many
#print axioms digits200

end SwitchPowers
