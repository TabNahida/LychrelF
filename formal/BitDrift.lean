import BitPhases

/-! With coprime binary periods and the high period odd, the
low potential must change by a nonzero residue after two periods.
This also forces the high period to be a multiple of three. -/
namespace Ribbon.Binary
open Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 4096

variable {u v n i j : Nat} {X Y : Word} {A B : Shade}

theorem prime2 (odd : v%2=1) : Nat.Coprime 2 v := by
  apply Nat.coprime_iff_gcd_eq_one.mpr
  have a := Nat.gcd_dvd_left 2 v
  have z := Nat.le_of_dvd (by decide : 0<2) a
  have p := Nat.gcd_pos_of_pos_left v (by decide : 0<2)
  by_cases e : Nat.gcd 2 v=2
  · have b := Nat.gcd_dvd_right 2 v;rw [e] at b;omega
  omega

theorem prime3 (ne : ¬3 ∣ v) : Nat.Coprime 3 v := by
  apply Nat.coprime_iff_gcd_eq_one.mpr
  have a := Nat.gcd_dvd_left 3 v
  have z := Nat.le_of_dvd (by decide : 0<3) a
  have p := Nat.gcd_pos_of_pos_left v (by decide : 0<3)
  by_cases e : Nat.gcd 3 v=3
  · have b := Nat.gcd_dvd_right 3 v;rw [e] at b;contradiction
  by_cases b : Nat.gcd 3 v=2
  · rw [b] at a;omega
  omega

theorem mulPeriod (p : Period X n) (k) : Period X (n*k) :=
  fun i => Window.congruent p i k

theorem unshift (p : Period X u) (t : Tone X A) (l : A (2*u)≠A 0) :
    u%2=0 := by
  by_cases h : u%2=0
  · exact h
  have r := twiceReturn t p (by omega)
  exact (l (by simpa using r 0)).elim

theorem drift (hu : 0<u) (hv : 0<v) (odd : v%2=1) (cop : Nat.Coprime u v)
    (px : Period X u) (py : Period Y v) (dx : Digits 2 X) (dy : Digits 2 Y)
    (nx : ¬FlatWord X) (ny : ¬FlatWord Y) (a : Tone X A) (b : Tone Y B)
    (rb : Returns B v) (g : ∀ i,Allowed (X i) (Y i) (A i) (B i)) :
    u%2=0 ∧ 3 ∣ v ∧ A (2*u)≠A 0 := by
  have r := (prime2 odd).mul_left cop
  have p : Period X (2*u) := by rw [Nat.mul_comm];exact mulPeriod px _
  have l : A (2*u)≠A 0 := by
    intro e
    have t := zeroMove a p e
    exact clash (by omega) hv p py dx dy nx ny a b t rb (independent hv r p py t rb g)
  refine ⟨unshift px a l,?_,l⟩
  apply Classical.byContradiction;intro ne
  have q : Period X (3*(2*u)) := by rw [Nat.mul_comm];exact mulPeriod p _
  have t := tripleReturn a px
  exact clash (by omega) hv q py dx dy nx ny a b t rb
    (independent hv ((prime3 ne).mul_left r) q py t rb g)

theorem num_add (i j : Nat) : num (i+j)=num i+num j := by
  apply Fin.ext
  change (i+j)%3=(i%3+j%3)%3
  rw [Nat.add_mod]

theorem stride (cop : Nat.Coprime n v) (dv : 3 ∣ v) (d : A n≠A 0) :
    ∃ s : Hue,s≠0 ∧ A n=A 0+s*num n := by
  have f : num n≠0 := by
    intro h
    have a : n%3=0 := congrArg Fin.val h
    have c := Nat.dvd_gcd (Nat.dvd_of_mod_eq_zero a) dv
    rw [Nat.coprime_iff_gcd_eq_one.mp cop] at c;omega
  exact (show ∀ x y z : Hue,z≠0 → x≠y → ∃ s : Hue,s≠0 ∧ x=y+s*z by decide) _ _ _ f d

theorem advance {s : Hue} (a : Tone X A) (p : Period X n)
    (even : n%2=0) (base : A n=A 0+s*num n) (k : Nat) :
    A (n*k)=A 0+s*num (n*k) := by
  induction k with
  | zero =>
    rw [Nat.mul_zero]
    exact (show ∀ x s : Hue,x=x+s*0 by decide) _ _
  | succ k ih =>
    have l : (n*k)%2=0 := by rw [Nat.mul_mod,even];simp
    rw [Nat.mul_succ,travel a p (n*k),sig,ite_eq_left l,ih,base,num_add]
    exact (show ∀ a x y s : Hue,a+s*x+(a+s*y-a)=a+s*(x+y) by decide) _ _ _ _

def Phases (X Y : Word) (A B : Shade) (s : Hue) :=
  ∀ i j, Allowed (X i) (Y j) (A i+sig i (s*(num j-num i))) (B j)

theorem fullPhases {s : Hue} (hv : 0<v) (cop : Nat.Coprime n v) (dv : 3 ∣ v)
    (p : Period X n) (q : Period Y v) (even : n%2=0)
    (a : Tone X A) (rb : Returns B v) (base : A n=A 0+s*num n)
    (g : ∀ i,Allowed (X i) (Y i) (A i) (B i)) : Phases X Y A B s := by
  intro i j
  obtain ⟨k,h⟩ := align hv cop i j
  have y : Y (i+n*k)=Y j := by rw [←periodic_mod q (i+n*k),h,periodic_mod q]
  have e : num (i+n*k)=num j := by
    apply Fin.ext
    change (i+n*k)%3=j%3
    rw [←Nat.mod_mod_of_dvd (i+n*k) dv,h,Nat.mod_mod_of_dvd j dv]
  rw [num_add] at e
  have m : A (n*k)-A 0=s*(num j-num i) := by
    rw [advance a p even base,←e]
    exact (show ∀ s a b c : Hue,a+s*c-a=s*(b+c-b) by decide) _ _ _ _
  have w := g (i+n*k)
  rwa [Window.congruent p,y,rb.residue h,travel a (mulPeriod p k) i,m] at w

theorem splitTones (hu : 0<u) (hv : 0<v) (odd : v%2=1) (cop : Nat.Coprime u v)
    (px : Period X u) (py : Period Y v) (dx : Digits 2 X) (dy : Digits 2 Y)
    (nx : ¬FlatWord X) (ny : ¬FlatWord Y) (e : Produced 2 X Y) :
    u%2=0 ∧ 3 ∣ v ∧ ∃ A B s,Tone X A ∧ Tone Y B ∧ Returns B v ∧ s≠0 ∧ Phases X Y A B s := by
  obtain ⟨B,b,rb⟩ := oddReturn py odd
  obtain ⟨c,d,h⟩ := e
  obtain ⟨A,a,g⟩ := extract dx dy b (c:=c) (d:=d) h
  obtain ⟨j,t,u0⟩ := drift hu hv odd cop px py dx dy nx ny a b rb g
  have r := (prime2 odd).mul_left cop
  obtain ⟨s,l,base⟩ := stride r t u0
  have p : Period X (2*u) := by rw [Nat.mul_comm];exact mulPeriod px _
  exact ⟨j,t,A,B,s,a,b,rb,l,fullPhases hv r t p py (by omega) a rb base g⟩

#print axioms splitTones
end Ribbon.Binary
