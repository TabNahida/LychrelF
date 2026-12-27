import FiveFamily

/-! All five-digit shifts satisfy a single arithmetic constraint.
The incoming carries into the second pair from its two sides coincide
throughout the width-preserving part. -/
namespace SmallShift
open Shift RecoverBase Middle PowerRoots
set_option maxHeartbeats 4200000
variable {b m x r k a f c d e g y H J z : Nat} {hb : 1<b}

theorem identical {s t : Nat} (h : Pre b m s t a f c d)
    (l : f=0) (q : c=0) : a=d := by
  induction h with
  | beginAt => rfl
  | more _ col ih =>
    have := ih (by omega) (by omega)
    unfold Col at col
    omega

structure Five (b m k a c d e f g H J y z : Nat) : Prop where
  big : 2≤m
  positive : 0<k
  size : b=m*k+a
  left : a<m
  center : c<m
  right : d<m
  u : e≤1
  v : f≤1
  w : g≤1
  digit : H<b
  near : J<b
  top : y+f=b*e+H
  out : y+2=b*g+k
  partialSum : y+b*(a+d)=m*(e+J)+c
  endSum : z+g=b*f+J
  middle : z+b*(c+c)=m*(H+H)+d+d
  equal : c=0 → a=d

theorem equations (s : Schedule hb x r) (delay : 0<r) (len : width hb x=5) :
    Five b (2^r) (outerK hb x) (pre hb x r 1) (pre hb x r 2) (pre hb x r 3)
      (bit hb x r 1) (bit hb x r 2) (bit hb x r 3) (high hb x 2) (low hb x 1)
      (finalSum hb x r 1) (finalSum hb x r 2) := by
  obtain ⟨l,j,p⟩ := second s (by omega)
  rw [len] at j p
  have h := history s (j:=1) (by omega) (Nat.le_refl r)
  have w := history s (j:=2) (by omega) (Nat.le_refl r)
  have q := w.total
  have mid : high hb x 2=low hb x 2 := by
    have z := across hb (show 2<width hb x by omega)
    rw [len] at z
    exact z
  have a := (reflectBit s (i:=2) (by omega)).2
  have t := (reflectBit s (i:=3) (by omega)).2
  rw [len] at a t
  rw [a,t,←mid] at q
  have jk := across hb (show 3<width hb x by omega)
  rw [len] at jk
  have endSum := (lastColumn s (j:=2) (by omega)).2.2.2.2.2.2.2.1
  rw [jk] at endSum
  have bounds := h.bounds
  rw [a] at bounds
  refine ⟨Nat.pow_le_pow_right (show 0<2 by decide) (show 1≤r from delay),
    (pkBound hb x).1,(firstPair s).1,bounds.1,bounds.2.2.1,bounds.2.2.2,
    bit_bound hb _ _,bit_bound hb _ _,bit_bound hb _ _,small hb _ _,small hb _ _,
    l,j,p,?_,q,?_⟩
  · unfold finalSum bit
    rcases endSum with ⟨u,h⟩|⟨u,h⟩ <;> rw [u] <;> simp <;> omega
  intro zero
  have f := identical h (firstPair s).2.2.1 zero
  rw [a] at f
  exact f

namespace Five
variable (v : Five b m k a c d e f g H J y z)
include v

theorem centerPlace :
    (e=g ∧ H+2=k+f) ∨ (e=0 ∧ g=1 ∧ k=1 ∧ f=0 ∧ H+1=b) := by
  obtain ⟨big,pos,size,_,_,_,u,v,w,h,_,t,o,_⟩ := v
  have le := Nat.mul_le_mul_right k big
  rcases (show e=0 ∨ e=1 by omega) with l|l <;>
    rcases (show g=0 ∨ g=1 by omega) with r|r <;>
    rw [l] at t <;> rw [r] at o <;>
    simp only [Nat.mul_zero,Nat.mul_one] at t o <;> omega

theorem regular : e=g ∧ H+2=k+f := by
  rcases v.centerPlace with h|⟨rfl,rfl,rfl,rfl,high⟩
  · exact h
  obtain ⟨big,_,size,lt,ct,dt,_,_,_,_,near,_,o,p,q,w,_⟩ := v
  simp only [Nat.mul_one,Nat.mul_zero,Nat.zero_add,Nat.add_zero] at *
  have sum := congrArg (m*·) high
  rw [Nat.mul_add,Nat.mul_one,Nat.mul_comm m b] at sum
  rw [Nat.mul_add,Nat.mul_add] at w
  have full : m=c+1 := by
    by_cases h : c+1<m
    · have := Nat.mul_le_mul_left b (show c+2≤m by omega)
      rw [Nat.mul_add] at this
      omega
    omega
  have h := congrArg (b*·) full
  rw [Nat.mul_add,Nat.mul_one] at h
  have digit : J+1=2*(a+d+1) := by omega
  have l := congrArg (m*·) digit
  rw [Nat.mul_add m J,Nat.mul_one,Nat.mul_left_comm m 2] at l
  have z1 : b*(a+d+1)=(2*m)*(a+d+1) := by
    rw [Nat.mul_add b,Nat.mul_one,Nat.mul_assoc]
    omega
  have e := Nat.mul_lt_mul_of_pos_right (show b<2*m by omega)
    (show 0<a+d+1 by omega)
  omega

theorem quiet : c=0 ∧ a=d := by
  obtain ⟨_,h⟩ := v.regular
  have a0 := v.size
  have lo := v.v
  have g := v.right
  have e := v.middle
  have t := Nat.mul_le_mul_left m (show H+1≤k by omega)
  rw [Nat.mul_add,Nat.mul_one] at t
  rw [Nat.mul_add,Nat.mul_add] at e
  have l : c=0 := by
    by_cases q : c=0
    · exact q
    have : b≤b*c := by simpa using Nat.mul_le_mul_left b (show 1≤c by omega)
    omega
  exact ⟨l,v.equal l⟩

theorem inner :
    J+2*m*(2-f)=b*(2-f)+e := by
  obtain ⟨same,h⟩ := v.regular
  obtain ⟨ct,ad⟩ := v.quiet
  have eq := congrArg (m*·) h
  rw [Nat.mul_add,Nat.mul_add] at eq
  obtain ⟨_,_,size,_,_,_,_,hi,_,_,_,_,_,_,q,w,_⟩ := v
  rw [ct,Nat.zero_add,Nat.mul_zero,Nat.add_zero,Nat.mul_add] at w
  rcases (show f=0 ∨ f=1 by omega) with s|s <;> rw [s] at q eq ⊢ <;>
    simp only [Nat.mul_zero,Nat.mul_one,Nat.sub_zero,show 2-1=1 by decide] at q eq ⊢ <;> omega

theorem two : 2≤k := by
  have a0 := v.inner
  have left := v.quiet.1
  obtain ⟨big,pos,size,lt,_,_,u,v,w,_,_,_,o,p,_,_,_⟩ := v
  by_cases h : k=1
  · rw [h,Nat.mul_one] at size
    rcases (show f=0 ∨ f=1 by omega) with ff|ff <;>
      rw [ff] at a0 <;> simp only [Nat.sub_zero,show 2-1=1 by decide,Nat.mul_one] at a0
    · omega
    have j : J=0 ∧ e=1 ∧ g=1 ∧ 0<a := by
      by_cases q : g=0
      · rw [q,Nat.mul_zero] at o
        omega
      omega
    have ge : b≤b*(a+d) := by simpa using Nat.mul_le_mul_left b (show 1≤a+d by omega)
    rw [j.1,j.2.1,Nat.add_zero,Nat.mul_one] at p
    rw [j.2.2.1,Nat.mul_one] at o
    omega
  omega

end Five
end SmallShift
