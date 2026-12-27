import FiveTimes

/-! Constraints at the two inner pairs of a six-place shift. -/
namespace SmallShift
open Shift Middle PowerRoots RecoverBase
set_option maxHeartbeats 4000000
variable {b m x r k a f c d e g h w H J R y z u : Nat} {hb : 1<b}

theorem middleEqual (t : Pre b m x y a f c d) (same : c=d) : a=d := by
  induction t with
  | beginAt => rfl
  | more _ col ih =>
    unfold Col at col
    have := ih (by omega)
    omega

theorem paired (t : Pre b m x y a f c d) (zero : f=0) (size : m≤b) :
    a=d ∨ y+1=b ∨ 2*b≤y+m := by
  induction t with
  | beginAt => simp
  | @more m x s a f c d i j k l p q prev col ih =>
    have w := prev.bounds
    unfold Col at col
    rcases ih (by omega) (by omega) with h|h|h <;> omega

structure Six (b m k a c w e f h H J R y z : Nat) : Prop where
  big : 2≤m
  positive : 0<k
  size : b=m*k+a
  left : a<m
  center : c<m
  right : w<m
  u : e≤1
  v : f≤1
  l : h≤1
  digit : H<b
  near : R<b
  top : y+f=b*e+H
  out : y+2=b*h+k
  partialSum : y+b*(a+w)=m*(e+R)+c
  endSum : z+h=b*f+R
  adjacent : J+h=R+f
  middle : z+b*(c+c)=m*(H+J)+c+w
  edge : Pre b m (e+R) y a 0 c w

theorem centerEnds (q : z+g=b*f+J) (t : z+h=b*g+R)
    (l : g≤1) (s : f≤1) (w : h≤1) (p : J<b) (r : R<b) :
    f=g ∧ J+h=R+f := by
  rcases (show f=0 ∨ f=1 by omega) with a|a <;>
    rcases (show g=0 ∨ g=1 by omega) with v|v <;>
    rw [a,v] at q <;> rw [v] at t <;>
    simp only [Nat.mul_one,Nat.mul_zero] at q t <;> omega

theorem sixEquations (s : Schedule hb x r) (delay : 0<r) (len : width hb x=6) :
    Six b (2^r) (outerK hb x) (pre hb x r 1) (pre hb x r 2) (pre hb x r 4)
      (bit hb x r 1) (bit hb x r 2) (bit hb x r 4)
      (high hb x 2) (high hb x 3) (low hb x 1)
      (finalSum hb x r 1) (finalSum hb x r 2) ∧
      pre hb x r 2=pre hb x r 3 := by
  obtain ⟨l,j,p⟩ := second s (by omega)
  rw [len] at j p
  have h := history s (j:=1) (by omega) (Nat.le_refl r)
  have w := history s (j:=2) (by omega) (Nat.le_refl r)
  have q := w.total
  have mid : high hb x 3=low hb x 2 := by
    have z := across hb (show 3<width hb x by omega)
    rw [len] at z
    exact z
  obtain ⟨g,a⟩ := reflectBit s (i:=2) (by omega)
  obtain ⟨v,t⟩ := reflectBit s (i:=3) (by omega)
  rw [len] at g a v t
  have same : pre hb x r 2=pre hb x r 3 :=
    (middleEqual w t.symm).trans t
  rw [a,t,←mid] at q
  have col := lastColumn s (j:=2) (by omega)
  rw [lowMore hb s.pos,g,v] at col
  have z : finalSum hb x r 2+bit hb x r 3=b*bit hb x r 2+high hb x 3 := by
    rcases col.2.2.2.2.2.2.2.1 with ⟨eq,z⟩|⟨eq,z⟩ <;>
      unfold bit finalSum <;> rw [eq] <;> simp <;> omega
  have ff : finalSum hb x r 2+bit hb x r 4=b*bit hb x r 3+low hb x 1 := by
    rcases col.2.2.2.2.2.2.2.2 with ⟨eq,z⟩|⟨eq,z⟩ <;>
      change bit hb x r 3=_ at eq <;> rw [eq] <;>
      simp only [Nat.mul_zero,Nat.mul_one,Nat.zero_add] <;> exact z
  obtain ⟨a0,h0⟩ := centerEnds z ff (bit_bound hb _ _) (bit_bound hb _ _)
    (bit_bound hb _ _) (small hb _ _) (small hb _ _)
  rw [←a0] at ff
  rw [(firstPair s).2.2.1,a,←(nextBits s).1] at h
  have bounds := h.bounds
  refine ⟨⟨Nat.pow_le_pow_right (show 0<2 by decide) (show 1≤r from delay),
    (pkBound hb x).1,(firstPair s).1,bounds.1,bounds.2.2.1,bounds.2.2.2,
    bit_bound hb _ _,bit_bound hb _ _,bit_bound hb _ _,small hb _ _,small hb _ _,
    l,j,p,ff,h0,?_,h⟩,same⟩
  change finalSum hb x r 2+b*(pre hb x r 2+pre hb x r 3)=
    2^r*(high hb x 2+high hb x 3)+pre hb x r 3+pre hb x r 4 at q
  rw [←same] at q
  exact q

end SmallShift
