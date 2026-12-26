import MiddleFlat

/-! The outer sum controls the time required to gain a digit. -/
namespace Middle
open Ordinary (orbit)
variable {b : Nat} (hb : 1 < b)

theorem width_pos {n : Nat} (p : 0 < n) : 0 < width hb n := by
  have a := within hb n
  by_cases z : width hb n = 0
  · rw [z,Nat.pow_zero] at a; omega
  omega

theorem outer {n : Nat} (p : 0 < n) (still : width hb (next b n) = width hb n) :
    2*pair hb n 0 ≤ pair hb (next b n) 0 := by
  have a := low_column hb n 0
  have z : lower hb n 0 = 0 := rfl
  have g : upper hb n 0 = 0 := by have := (grows hb n p).1; omega
  have h := high_column hb n 0 (width_pos hb p)
  simp only [g,Nat.mul_zero,Nat.zero_add] at h
  have y : high hb (next b n) 0 < b := small hb _ _
  have c : lower hb n (0+1) = 0 := by
    rcases either hb (n:=n) (j:=0+1) with l|l
    · exact l
    rw [l,Nat.mul_one] at a; omega
  rw [c,Nat.mul_zero] at a
  unfold pair at *
  omega

def score (n : Nat) := Nat.log2 (pair hb n 0)

theorem outer_pos {n : Nat} (p : 0 < n) : 0 < pair hb n 0 :=
  Nat.add_pos_right _ (leading hb p)

theorem scoring {n : Nat} (p : 0 < n) (still : width hb (next b n) = width hb n) :
    score hb n < score hb (next b n) := by
  have a : 2^score hb n ≤ pair hb n 0 := Nat.log2_self_le (Nat.ne_of_gt (outer_pos hb p))
  have b' : pair hb (next b n) 0 < 2^(score hb (next b n)+1) := Nat.lt_log2_self
  have h := outer hb p still
  apply Classical.byContradiction
  intro bad
  have := Nat.pow_le_pow_right (by decide : 0 < 2)
      (show score hb (next b n)+1 ≤ score hb n+1 by omega)
  rw [Nat.pow_succ _ (score hb n)] at this
  omega

theorem limited {n k : Nat} (cap : b ≤ 2^k+1) (p : 0 < n) : score hb n ≤ k+1 := by
  have a : 2^score hb n ≤ pair hb n 0 := Nat.log2_self_le (Nat.ne_of_gt (outer_pos hb p))
  have x : low hb n 0 < b := small hb _ _
  have y : high hb n 0 < b := small hb _ _
  unfold pair at a
  apply Classical.byContradiction
  intro bad
  have := Nat.pow_le_pow_right (by decide : 0 < 2) (show k+1+1 ≤ score hb n by omega)
  rw [Nat.pow_succ,Nat.pow_succ] at this
  omega

theorem growth {n k : Nat} (p : 0 < n) (cap : b ≤ 2^k+1) (t : Nat) :
    width hb n ≤ width hb (orbit b n t) ∧ width hb (orbit b n t) ≤ width hb n+t ∧
    t+(k+2)*width hb n+score hb n ≤ (k+2)*width hb (orbit b n t)+score hb (orbit b n t) := by
  induction t with
  | zero => simp [orbit]
  | succ t ih =>
    let m := orbit b n t
    have q : 0 < m := (Ordinary.increasing hb p t).1
    have h := length_step hb m
    change width hb n ≤ width hb (next b m) ∧ width hb (next b m) ≤ width hb n+(t+1) ∧
      t+1+(k+2)*width hb n+score hb n ≤ (k+2)*width hb (next b m)+score hb (next b m)
    change width hb n ≤ width hb m ∧ width hb m ≤ width hb n+t ∧
      t+(k+2)*width hb n+score hb n ≤ (k+2)*width hb m+score hb m at ih
    by_cases a : width hb (next b m) = width hb m
    · have := scoring hb q a
      rw [a]
      omega
    · have := limited hb cap q
      rw [show width hb (next b m) = width hb m+1 by omega,Nat.mul_add (k+2),Nat.mul_one]
      omega

theorem wait_bound {n k : Nat} (p : 0 < n) (cap : b ≤ 2^k+1) (t : Nat) :
    t+(k+2)*width hb n < (k+2)*(width hb (orbit b n t)+1) := by
  have := growth hb p cap t
  have := limited hb cap (Ordinary.increasing hb p t).1
  rw [Nat.mul_add,Nat.mul_one]
  omega

end Middle
