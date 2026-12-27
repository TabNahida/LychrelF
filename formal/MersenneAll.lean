import MersenneClock

/-! Exclude intermediate delays in all Mersenne bases. In fact only
divisibility by the carry-code modulus is needed. -/
namespace MersenneClock
open Shift Middle PowerRoots
set_option maxHeartbeats 2800000
variable {b m x y r j a f h k s t u v : Nat} {hb : 1<b}

theorem residue (hb : 1<b) (lt : 1<m) (odd : (m-1)%2=1) (size : 2*m≤b+1)
    (pre : Pre b m (h+k) y (m-1) 0 a f) (lim : k<b) (col : Col b y h 1 u v s t) :
    t=0 := by
  have total := pre.total
  have bound := pre.bounds
  have g : 0<m-1-f := by
    apply Decidable.byContradiction
    intro fail
    have n : m<b := by omega
    have l : m≤m-1+f := by omega
    have over := Nat.mul_le_mul_left b l
    rw [Nat.mul_comm b m] at over
    unfold Col at col
    by_cases eq : h=0
    · have z := Nat.mul_le_mul_left m (show h+k≤b-1 by omega)
      have e : m*(b-1)+m=m*b := by rw [←Nat.mul_succ,show (b-1).succ=b by omega]
      omega
    have z := Nat.mul_le_mul_left m (show h+k≤b by omega)
    omega
  have q := pre.invert
  rw [Nat.sub_self,Nat.sub_zero] at q
  have z := (q.stuck rfl).2.2 odd g
  unfold Col at col
  omega

theorem largeResidue (s : Schedule hb x r) (lt : 1<2^r) (div : 2^r ∣ b+1) :
    b+1=2^(r+1) := by
  obtain ⟨p,q,f,h⟩ := firstPair s
  have a : code (up hb x 1) r=2^r-1 := by
    have e : 2^r ∣ code (up hb x 1) r+1 := by
      have v : 2^r*(1+low hb x 0)+(code (up hb x 1) r+1)=b+1 := by omega
      rw [←v] at div
      exact (Nat.dvd_add_iff_right (Nat.dvd_mul_right _ _)).mpr div
    obtain ⟨k,z⟩ := e
    have t : k=1 := by
      by_cases w : 2≤k
      · have := Nat.mul_le_mul_left (2^r) w
        omega
      by_cases k0 : k=0
      · rw [k0,Nat.mul_zero] at z;omega
      omega
    rw [t,Nat.mul_one] at z
    omega
  have size : 2*2^r≤b+1 := by
    rw [Nat.mul_add,Nat.mul_one] at p
    omega
  have len : 1<width hb x := by
    by_cases e : width hb x=1
    · have v := rightEnd s
      rw [e] at v
      have z := congrArg Cut.a v
      change code (up hb x 1) r=0 at z
      omega
    have := nonempty hb s.pos
    omega
  have c := history s len (Nat.le_refl _)
  rw [a,f] at c
  have o : (2^r-1)%2=1 := by
    cases r with
    | zero => simp at lt
    | succ r =>
      rw [Nat.pow_succ']
      have := Nat.two_pow_pos r
      omega
  have z := residue hb lt o size c (small hb _ _) (secondCol s len)
  rw [z,Nat.add_zero,Nat.mul_one] at p
  rw [Nat.pow_succ']
  omega

theorem delay (hb : 2<b) (eq : 2^(j+1)=b+1) (pos : 0<x)
    (hit : Ordinary.orbit b x r=b*x) : r=1 ∨ r=j+1 := by
  cases r with
  | zero =>
    have t := Nat.mul_lt_mul_of_pos_right (by omega : 1<b) pos
    change x=b*x at hit
    omega
  | succ r =>
    by_cases e : r=0
    · exact Or.inl (by omega)
    right
    have z := schedule (by omega : 1<b) pos hit
    have a := (firstPair z).1
    rw [Nat.mul_add,Nat.mul_one] at a
    have lim : r≤j+1 := (Nat.pow_le_pow_iff_right (by decide : 1<2)).mp (by omega)
    have t := largeResidue z
      ((Nat.one_lt_pow_iff e).mpr (by decide))
      (by rw [←eq];exact Nat.pow_dvd_pow 2 lim)
    exact (Nat.pow_right_inj (by decide : 1<2)).mp (t.symm.trans eq.symm)

theorem all (hb : 2<b) (eq : 2^(j+1)=b+1) (pos : 0<x) (r : Nat) :
    Ordinary.orbit b x r=b*x ↔
      (r=1 ∧ ∃ d c, OneShift.Mask d c ∧ OneShift.seed b d c=x) ∨
      (r=j+1 ∧ ∃ d c, OneShift.Mask d c ∧ OneShift.Wide d c ∧ x=b*OneShift.seed b d c) := by
  constructor
  · intro hit
    rcases delay hb eq pos hit with e|e
    · rw [e] at hit
      exact Or.inl ⟨e,(OneShift.all hb pos).mp hit⟩
    · rw [e] at hit
      exact Or.inr ⟨e,(classification hb eq pos).mp hit⟩
  · rintro (⟨rfl,z⟩|⟨rfl,z⟩)
    · exact (OneShift.all hb pos).mpr z
    · exact (classification hb eq pos).mpr z

#print axioms all
end MersenneClock
