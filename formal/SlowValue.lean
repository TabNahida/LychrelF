import SlowPath

/-! A numerical test requiring only the input and one iterate.
The affine expression forces the right width and both trailing zeros. -/
namespace Slow
open Middle Shift Coded
open RunShell (Slice)
set_option maxHeartbeats 2500000
variable {b x y d h r k n : Nat} {hb : 1<b}

def Match (b d h x y : Nat) : Prop :=
  let P := b^h
  y + (b+1)*b^d*P = P*x+(b+1)*b^d*P*P

theorem Match.size (m : Match b d h x y) (hb : 1<b) (w : width hb x=d+2) :
    width hb y = width hb x + 2*h := by
  have ll : b^(d+1)≤x := by
    apply Classical.byContradiction; intro q
    have := length_limit hb (show x<b^(d+1) by omega)
    omega
  have ul := within hb x
  rw [w] at ul
  have p : 0<b^h := Nat.pow_pos (by omega)
  let q := (b+1)*b^d
  have a : b^(d+1)≤q := by unfold q; rw [Nat.pow_succ];grind
  have c : q≤b^(d+2) := by
    have v : b+1≤b^2 := by
      have := Nat.mul_le_mul_left b (show 2≤b by omega)
      rw [Nat.pow_two];omega
    unfold q
    rw [Nat.pow_add,Nat.mul_comm (b^d)]
    exact Nat.mul_le_mul_right _ v
  change y+q*b^h=b^h*x+q*b^h*b^h at m
  have bound (l z : Nat) (u : l≤z) :
      l*b^h*b^h + z*b^h ≤ z*b^h*b^h+l*b^h := by
    obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le u
    have e := Nat.le_mul_of_pos_right (j*b^h) p
    simp only [Nat.add_mul]
    omega
  have lo : b^(d+1+2*h) ≤ y := by
    have t := bound _ _ a
    have s := Nat.mul_le_mul_left (b^h) ll
    rw [Nat.pow_add,Nat.two_mul,Nat.pow_add b h h]
    grind
  have hi : y < b^(d+2+2*h) := by
    have t := bound _ _ c
    have s := Nat.mul_lt_mul_of_pos_left ul p
    rw [Nat.pow_add,Nat.two_mul,Nat.pow_add b h h]
    grind
  have v := length_limit hb hi
  have u := (Nat.pow_lt_pow_iff_right hb).mp (Nat.lt_of_le_of_lt lo (within hb y))
  omega

theorem Match.zeros (m : Match b d h x y) (hb : 1<b) (w : width hb x=d+2)
    (hp : 0<h) (d0 : 0<d) :
    low hb y 0=0 ∧ (low hb x 0=0 → low hb y 1=0) := by
  have p := positive hb (n:=x) (by omega)
  have z := m.size hb w
  cases h with
  | zero => omega
  | succ h =>
    let v := b^h*x+(b+1)*b^d*b^h*(b^(h+1)-1)
    have a : 0<v := Nat.lt_of_lt_of_le (Nat.mul_pos (Nat.pow_pos (by omega)) p)
      (Nat.le_add_right _ _)
    have u : y=b*v := by
      have t : b^(h+1)-1+1=b^(h+1) := by have := Nat.pow_pos (n:=h+1) (by omega : 0<b);omega
      unfold Match at m
      dsimp only at m
      unfold v
      rw [Nat.pow_succ] at m t ⊢
      grind
    rw [u,lowMore hb a 0]
    refine ⟨zeroLast hb a,?_⟩
    intro last
    have q : b∣x := by
      have l : low hb x 0=x%b := by
        unfold low
        rw [digits,dite_eq_right (by omega)]
        rfl
      rw [l] at last
      exact Nat.dvd_of_mod_eq_zero last
    have db : b∣b^d := by
      cases d with
      | zero => omega
      | succ i => exact ⟨b^i,by rw [Nat.pow_succ,Nat.mul_comm]⟩
    have e : b∣v := Nat.dvd_add (Nat.dvd_mul_left_of_dvd q _)
      (Nat.dvd_mul_right_of_dvd (Nat.dvd_mul_right_of_dvd
        (Nat.dvd_mul_left_of_dvd db _) _) _)
    obtain ⟨j,ej⟩ := e
    have jp : 0<j := by
      apply Classical.byContradiction;intro bad
      rw [show j=0 by omega,Nat.mul_zero] at ej;omega
    rw [ej,zeroLast hb jp]

theorem firstZero (hb : 1<b) (pow : 2^r=b) (p : 0<x) (pk : 0<k)
    (len : width hb (atTime b x (k*(r+1)))=width hb x+k)
    (last : low hb (atTime b x (k*(r+1))) 0=0) : low hb x 0=0 := by
  induction k with
  | zero => omega
  | succ k ih =>
    obtain ⟨e,_,_,z⟩ := split hb pow p len last
    cases k with
    | zero => simpa only [Nat.zero_mul,atTime,Ordinary.orbit] using z
    | succ k => exact ih (by omega) e z

#print axioms Match.zeros
end Slow
