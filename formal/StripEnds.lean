import FareyActual

/-! Two small exceptional masks. Only the low word is fixed. All
possible high words and entering carries are allowed. -/
namespace Ribbon.Farey
open Overlap
set_option maxHeartbeats 9000000
set_option maxRecDepth 4096
variable {u v m i j n : Nat} {c d : Nat → Bool} {X Y : Word}

def EndMask (X : Word) (u : Nat) :=
  X 0=0 ∧ X (u-1)=0 ∧ ∀ i, 0<i → i+1<u → X i=1

theorem reduced (pos : 0<u) (p : Period X u) (q : Period Y v)
    (dx : Digits 2 X) (dy : Digits 2 Y) (h : Segment 3 X Y c d m) (e : EndMask X u)
    (i : Nat) (l : i+1<m) :
    let w := if 0<i%u ∧ i%u+1<u then 1 else 0
    Y (i%v)+(c i).toNat=w+(c (i+2)).toNat ∧ (c i).toNat≤w+(c (i+1)).toNat ∧
      (c (i+1)).toNat≤1 ∧ (c i).toNat≤1 ∧ (c (i+2)).toNat≤1 ∧ Y (i%v)≤1 := by
  have a := (bits dx dy h (i:=i) (by omega)).2
  rw [←(bits dx dy h l).1] at a
  have t := (h i (by omega)).2.1
  have x : X i=(if 0<i%u ∧ i%u+1<u then 1 else 0) := by
    rw [←periodic_mod p i]
    have := Nat.mod_lt i pos
    split
    · exact e.2.2 _ (by omega) (by omega)
    · rcases show i%u=0 ∨ i%u=u-1 by omega with k|k
      · rw [k,e.1]
      rw [k,e.2.1]
  have bit (j) : (c j).toNat≤1 := by cases c j <;> decide
  have := dy i
  dsimp only
  rw [periodic_mod q,← x]
  change X i+(c (i+2)).toNat=Y i+(c i).toNat at a
  have := bit i;have := bit (i+1);have := bit (i+2)
  omega

theorem exclude3 (p : Period X 3) (q : Period Y 5) (dx : Digits 2 X)
    (dy : Digits 2 Y) (h : Segment 3 X Y c d m) (len : 11<m)
    (edge : X 0=0 ∧ X 2=0 ∧ ∀ i, 0<i → i+1<3 → X i=1) : False := by
  have all := reduced (by decide) p q dx dy h ⟨edge.1,edge.2.1,edge.2.2⟩
  have a0 := all 0 (by omega)
  have a1 := all 1 (by omega)
  have a2 := all 2 (by omega)
  have a3 := all 3 (by omega)
  have a4 := all 4 (by omega)
  have a5 := all 5 (by omega)
  have a6 := all 6 (by omega)
  have a7 := all 7 (by omega)
  have a8 := all 8 (by omega)
  have a9 := all 9 (by omega)
  have a10 := all 10 (by omega)
  simp only [Nat.reduceAdd,Nat.reduceMod,Nat.reduceLT,and_true,and_false,ite_true,ite_false] at *
  omega

theorem exclude5 (p : Period X 5) (q : Period Y 7) (dx : Digits 2 X)
    (dy : Digits 2 Y) (h : Segment 3 X Y c d m) (len : 29<m)
    (edge : X 0=0 ∧ X 4=0 ∧ ∀ i, 0<i → i+1<5 → X i=1) : False := by
  have all := reduced (by decide) p q dx dy h ⟨edge.1,edge.2.1,edge.2.2⟩
  have a0 := all 0 (by omega)
  have a1 := all 1 (by omega)
  have a2 := all 2 (by omega)
  have a3 := all 3 (by omega)
  have a4 := all 4 (by omega)
  have a5 := all 5 (by omega)
  have a6 := all 6 (by omega)
  have a7 := all 7 (by omega)
  have a8 := all 8 (by omega)
  have a9 := all 9 (by omega)
  have a10 := all 10 (by omega)
  have a11 := all 11 (by omega)
  have a12 := all 12 (by omega)
  have a13 := all 13 (by omega)
  have a14 := all 14 (by omega)
  have a15 := all 15 (by omega)
  have a16 := all 16 (by omega)
  have a17 := all 17 (by omega)
  have a18 := all 18 (by omega)
  have a19 := all 19 (by omega)
  have a20 := all 20 (by omega)
  have a21 := all 21 (by omega)
  have a22 := all 22 (by omega)
  have a23 := all 23 (by omega)
  have a24 := all 24 (by omega)
  have a25 := all 25 (by omega)
  have a26 := all 26 (by omega)
  have a27 := all 27 (by omega)
  have a28 := all 28 (by omega)
  simp only [Nat.reduceAdd,Nat.reduceMod,Nat.reduceLT,and_true,and_false,ite_true,ite_false] at *
  omega

theorem maskSize (hu : 3≤u) (e : EndMask X u) : total X u+2=u := by
  obtain ⟨k,hk⟩ : ∃ k,u=k+2 := ⟨u-2,by omega⟩
  subst u
  have z : total X (k+1)+1=k+1 :=
    sumInside e.1 (fun j a b => e.2.2 j a (by omega)) (by omega)
  have f : X (k+1)=0 := e.2.1
  rw [total,f];omega

theorem excludeEnd (hu : 3≤u) (eq : v=u+2) (odd : u%2=1)
    (p : Period X u) (q : Period Y v) (dx : Digits 2 X) (dy : Digits 2 Y)
    (h : Segment 3 X Y c d m) (hm : u*v+u+v≤m+3)
    (f : c 0=c (u*v) ∨ d 0=d (u*v)) (e : EndMask X u) : False := by
  have a : Consecutive X Y :=
    ⟨0,fun i => by have := dx i;omega,fun i => by have := dy i;omega⟩
  have t := bitTotal (by decide) h a (show u*v≤m by omega)
  have sz : total X (u*v)+4=u*u := by
    rw [Nat.mul_comm,total_blocks p,eq,Nat.add_mul]
    have l := congrArg (u * ·) (maskSize hu e)
    rw [Nat.mul_add] at l
    have := maskSize hu e
    omega
  rw [total_blocks q] at t
  have bit (x : Bool) : x.toNat≤1 := by cases x <;> decide
  have := bit (c (u*v));have := bit (d (u*v));have := bit (d 0);have := bit (c 0)
  have left : u*(total Y v) < u*u := by omega
  have sl : total Y v+1≤u := by
    by_cases l : total Y v+1≤u
    · exact l
    have := Nat.mul_le_mul_left u (show u≤total Y v by omega);omega
  have k := Nat.mul_le_mul_left u sl
  rw [Nat.mul_succ] at k
  rcases show u=3 ∨ u=5 by omega with z|z <;> subst u <;> subst v
  · exact exclude3 p q dx dy h (by omega) e
  exact exclude5 p q dx dy h (by omega) e

#print axioms excludeEnd
end Ribbon.Farey
