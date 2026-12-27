import RibbonEmbed

/-! Least periods of first and second differences of rational floors.
No primality or height bound is used. -/
namespace Ribbon.Farey
open Overlap
set_option maxHeartbeats 4000000

variable {p a o d i t u v r s : Nat}

def stair (p a o i : Nat) := (i*a+o)/p
def jump (p a o d : Nat) : Word := fun i => stair p a o (i+d) - stair p a o i

theorem step (hp : 0<p) (a o d i : Nat) :
    jump p a o d i = (d*a)/p + if p≤(i*a+o)%p+(d*a)%p then 1 else 0 := by
  unfold jump stair
  rw [show (i+d)*a+o=(i*a+o)+d*a by grind,Nat.add_div hp,Nat.add_assoc,Nat.add_sub_cancel_left]

theorem first (hp : 0<p) (ha : a<p) (o i : Nat) : jump p a o 1 i≤1 := by
  rw [step hp, Nat.one_mul,Nat.div_eq_of_lt ha];split <;> omega

theorem up (p a o i d : Nat) : stair p a o i≤stair p a o (i+d) :=
  Nat.div_le_div_right (Nat.add_le_add_right (Nat.mul_le_mul_right a (by omega)) _)

theorem split (p a o i : Nat) : jump p a o 2 i=jump p a o 1 i+jump p a o 1 (i+1) := by
  have := up p a o i 1
  have e : stair p a o (i+1)≤stair p a o (i+2) := up p a o (i+1) 1
  unfold jump
  rw [show i+1+1=i+2 by omega];omega

theorem residue (hp : 0<p) (cop : Nat.Coprime p a) (o : Nat) (hi : i<p) :
    ∃ k, (k*a+o)%p=i := by
  let P := fun j => ∃ k, (k*a+o)%p=j%p
  have per (j) : P (j+p) ↔ P j := by unfold P;rw [Nat.add_mod_right]
  have go : Moves P a := by
    rintro j ⟨k,eq⟩
    refine ⟨k+1,?_⟩
    rw [show (k+1)*a+o=k*a+o+a by grind,←Nat.mod_add_mod,eq,Nat.mod_add_mod]
  obtain ⟨k,e⟩ := cover hp cop per o ⟨0,by simp⟩ go i
  exact ⟨k,by rwa [Nat.mod_eq_of_lt hi] at e⟩

theorem turn (hp' : p ∣ t*a) : (i*a+o)%p=((i+t)*a+o)%p := by
  obtain ⟨j,h⟩ := hp'
  rw [show (i+t)*a+o=i*a+o+t*a by grind,h,Nat.add_mul_mod_self_left]

theorem least (hp : 0<p) (cop : Nat.Coprime p a) (hd : 0<d) (dp : d<p)
    (o : Nat) : Primitive (jump p a o d) p := by
  constructor
  · intro i
    rw [step hp,step hp,←turn (Nat.dvd_mul_right p a)]
  intro t e
  apply cop.dvd_of_dvd_mul_right
  have nz : 0<(d*a)%p := by
    by_cases h : (d*a)%p=0
    · have := Nat.le_of_dvd hd (cop.dvd_of_dvd_mul_right (Nat.dvd_of_mod_eq_zero h))
      omega
    omega
  have lt := Nat.mod_lt (d*a) hp
  have rot (r : Nat) (hr : r<p) :
      p≤(r+(t*a)%p)%p+(d*a)%p ↔ p≤r+(d*a)%p := by
    obtain ⟨j,jr⟩ := residue hp cop o hr
    have f := e j
    rw [step hp,step hp,show (j+t)*a+o=j*a+o+t*a by grind,Nat.add_mod _ (t*a) p,jr] at f
    split at f <;> split at f <;> omega
  have z := rot 0 hp
  have m := Nat.mod_lt (t*a) hp
  rw [Nat.zero_add,Nat.zero_add,Nat.mod_eq_of_lt m] at z
  apply Nat.dvd_of_mod_eq_zero
  by_cases l : (t*a)%p=0
  · exact l
  have k := rot (p-1) (by omega)
  rw [show p-1+t*a%p=t*a%p-1+p by omega,Nat.add_mod_right,Nat.mod_eq_of_lt
    (show t*a%p-1<p by omega)] at k
  omega

/-- Consecutive reduced fractions r/u < s/v. -/
structure Pair (u v r s : Nat) : Prop where
  left : 3≤u
  right : 3≤v
  rpos : 1≤r
  spos : 1≤s
  rlt : r<u
  slt : s<v
  det : u*s=v*r+1

theorem pair (hu : 3≤u) (hv : 3≤v) (cop : Nat.Coprime u v) :
    ∃ r s, Pair u v r s := by
  obtain ⟨k,h⟩ := residue (by omega : 0<v) cop.symm 0 (by omega : 1<v)
  let s := k%v
  let r := (s*u)/v
  have st : s<v := Nat.mod_lt k (by omega)
  have eq : (s*u)%v=1 := by unfold s;rw [Nat.mod_mul_mod];simpa using h
  have det : u*s=v*r+1 := by
    rw [Nat.mul_comm u s,←eq];exact (Nat.div_add_mod _ _).symm
  have pos : 1≤s := by
    by_cases h : s=0
    · rw [h,Nat.mul_zero] at det;omega
    omega
  have a : 1≤r := by
    have := Nat.mul_le_mul_left u pos
    by_cases h : r=0
    · rw [h,Nat.mul_zero] at det;rw [Nat.mul_one] at this;omega
    exact Nat.pos_of_ne_zero h
  have b : r<u := by
    by_cases e : u≤r
    · have := Nat.mul_lt_mul_of_pos_left st (by omega : 0<u)
      have f := Nat.mul_le_mul_left v e
      rw [Nat.mul_comm v u] at f;omega
    omega
  exact ⟨r,s,hu,hv,a,pos,b,st,det⟩

theorem Pair.cops (h : Pair u v r s) : Nat.Coprime u r ∧ Nat.Coprime v s := by
  have one (z : Nat) (x : z ∣ u*s) (y : z ∣ v*r) : z=1 := by
    rw [h.det] at x
    exact Nat.dvd_one.mp ((Nat.dvd_add_right y).mp x)
  constructor
  · exact Nat.coprime_iff_gcd_eq_one.mpr (one _
      (Nat.dvd_mul_right_of_dvd (Nat.gcd_dvd_left u r) s)
      (Nat.dvd_mul_left_of_dvd (Nat.gcd_dvd_right u r) v))
  exact Nat.coprime_iff_gcd_eq_one.mpr (one _
    (Nat.dvd_mul_left_of_dvd (Nat.gcd_dvd_right v s) u)
    (Nat.dvd_mul_right_of_dvd (Nat.gcd_dvd_left v s) r))

#print axioms least
end Ribbon.Farey
