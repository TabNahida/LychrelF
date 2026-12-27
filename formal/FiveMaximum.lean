import FiveBalance

/-! Exact boundary of the five-place cases. -/
namespace SmallShift
open Shift Middle
set_option maxHeartbeats 3200000
variable {b m x r k a c d e f g H J y z : Nat} {hb : 1<b}

theorem Five.maximum (v : Five b m k a c d e f g H J y z) (even : m%2=0) :
    (m=2 ∧ b=4) ∨ (m=4 ∧ b=29) ∨ (4≤m ∧ b≤m*m+m/2-1) := by
  obtain ⟨n,pos,size,eq⟩ := v.parameters
  have lo := v.big
  have key := v.size
  have large := v.two
  have bit := v.u
  have bit' := v.v
  have small := v.left
  by_cases zero : f=0
  · obtain ⟨three,up⟩ := v.shortBit zero
    rw [zero,Nat.sub_zero] at size
    by_cases low : m=2
    · subst m
      rcases (show k=2 ∨ k=3 by omega) with hk|hk <;> rw [hk] at key eq <;>
        rcases (show a=0 ∨ a=1 by omega) with ha|ha <;> rw [ha] at key eq <;>
        simp only [show 3-2=1 by decide,show 2-2=0 by decide,Nat.mul_zero,Nat.mul_one] at eq <;>
        omega
    have q := Nat.mul_le_mul_right m (show 4≤m by omega)
    omega
  have on : f=1 := by omega
  by_cases one : n=1
  · subst n
    have h := v.oneBound even on size eq
    omega
  obtain ⟨lim,fit⟩ := v.firstBound on (by omega) size eq
  have q := Nat.mul_le_mul_left m lim
  by_cases low : m=2
  · rw [low] at key
    omega
  omega

def cap (p : Nat) :=
  let m := 2^(p-1)
  if p=3 then 29 else m*m+m/2-1

theorem stepTwo (hb : 1<b) (pos : 0<x) (hit : Ordinary.orbit b x 2=b*x)
    (diff : Ordinary.rev b x≠x) : 6≤Ordinary.width b x := by
  have s := schedule hb pos hit
  have l : 5≤width hb x := by
    have h := minimum hb pos (r:=1) (by decide) hit diff
    rw [Ordinary.width_eq hb] at h
    exact h
  rw [Ordinary.width_eq hb]
  change 6≤width hb x
  by_cases size : width hb x=5
  · have g := (equations s (by decide) size).maximum (by decide)
    have z : b=2^2 := by simp at g;omega
    exact (diff ((PalShift.criterion hb pos hit).mpr z)).elim
  omega

theorem sharpTwo :
    0<(312:Nat) ∧ Ordinary.width 3 312=6 ∧ Ordinary.rev 3 312≠312 ∧
    Ordinary.orbit 3 312 2=3*312 := by decide +kernel

theorem ceiling (hb : 1<b) (pos : 0<x) (hit : Ordinary.orbit b x (r+3)=b*x)
    (size : Ordinary.width b x=5) : b≤cap (r+3) := by
  have s := schedule hb pos hit
  rw [Ordinary.width_eq hb] at size
  have even : 2^(r+2)%2=0 := by rw [Nat.pow_succ,Nat.mul_mod_left]
  have h := (equations s (by omega) size).maximum even
  unfold cap
  simp only [show r+3-1=r+2 by omega]
  cases r with
  | zero => simp at h ⊢;omega
  | succ j =>
    have lim : 8≤2^(j+1+2) := Nat.pow_le_pow_right (show 0<2 by decide)
      (show 3≤j+1+2 by omega)
    rw [ite_eq_right (by omega)]
    omega

theorem sharpFive (r : Nat) :
    let b := cap (r+3)
    1<b ∧ ∃ x, 0<x ∧ Ordinary.width b x=5 ∧ Ordinary.rev b x≠x ∧
      Ordinary.rev b (Ordinary.orbit b x 1)=Ordinary.orbit b x 1 ∧
      Ordinary.orbit b x (r+3)=b*x := by
  cases r with
  | zero =>
    change 1<(29:Nat) ∧ _
    refine ⟨by decide,value 29 [1,1,6,22,6],?_⟩
    decide +kernel
  | succ j =>
    have g := attain (j+1)
    dsimp only [cap] at *
    rw [ite_eq_right (by omega)]
    exact ⟨g.1,_,g.2⟩

#print axioms stepTwo
#print axioms sharpTwo
#print axioms ceiling
#print axioms sharpFive
end SmallShift
