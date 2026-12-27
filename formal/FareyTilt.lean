import FareyDecode

/-! In an ordinary ternary window, the decomposition of one side
into adjacent pairs also constrains the other side. -/
namespace Ribbon.Farey
open Overlap
set_option maxHeartbeats 6000000
variable {u v i j n k m : Nat} {X A Y : Word} {c d : Nat → Bool}

def tilt (A : Word) (c : Nat → Bool) (i : Nat) : Int :=
  (A i : Int)+(c (i+1)).toNat-(c i).toNat

theorem bits (dx : Digits 2 X) (dy : Digits 2 Y) (h : Segment 3 X Y c d m)
    (hi : i<m) : c (i+1)=d i ∧ X i+(d (i+1)).toNat=Y i+(c i).toNat :=
  ordinary (by decide : 3≤3) (a:=0) (by have := dx i;omega)
    (by have := dy i;omega) (h i hi).1

theorem readHigh (dx : Digits 2 X) (dy : Digits 2 Y) (a : Reads X A)
    (h : Segment 3 X Y c d m) (hi : i+1<m) :
    tilt A c i+tilt A c (i+1)=(Y i : Int) := by
  have z := (bits dx dy h (i:=i) (by omega)).2
  rw [←(bits dx dy h hi).1,a] at z
  unfold tilt;omega

theorem tiltLower (a : Reads X A) (h : Segment 3 X Y c d m)
    (hi : i<m) (e : A (i+1)=0) : 0≤tilt A c i := by
  have z := (h i hi).2.1
  rw [a,e] at z
  have v : (c i).toNat≤1 := by cases c i <;> decide
  unfold tilt
  cases f : c (i+1) <;> rw [f] at z <;> simp at z ⊢ <;> omega

theorem pullEven {B : Nat → Int} (d : 0<n) (even : n%2=0)
    (start : B 0 + B 1=0) (stop : B n+B (n+1)=0)
    (mid : ∀ j, 0<j → j<n → B j+B (j+1)=1) : B 0+B (n+1)= -1 := by
  have g (k : Nat) (l : 2*k+1<n) : B (2*k+1)=B 1 := by
    induction k with
    | zero => rfl
    | succ k ih =>
      have a := mid (2*k+1) (by omega) (by omega)
      have c := mid (2*k+1+1) (by omega) (by omega)
      rw [show 2*(k+1)+1=2*k+1+1+1 by omega]
      have := ih (by omega)
      omega
  have a := g ((n-2)/2) (by omega)
  rw [show 2*((n-2)/2)+1=n-1 by omega] at a
  have l := mid (n-1) (by omega) (by omega)
  rw [show n-1+1=n by omega] at l
  omega

theorem away (hu : 0<u) (p : Period X u) (dx : Digits 2 X)
    (nx : ¬FlatWord X) (a : Reads X A) (j : Nat) :
    ∃ i, A (i+1)=0 ∧ A (i+j+2)=0 := by
  obtain ⟨k,x⟩ := zeroBit dx nx
  have z := a (k+u)
  rw [p,x] at z
  let t := k+u-1
  have y : A (t+1)=0 ∧ A (t+2)=0 := by
    rw [show t+1=k+u by unfold t;omega,show t+2=k+u+1 by unfold t;omega];omega
  by_cases l : A (t+j+2)=0
  · exact ⟨t,y.1,l⟩
  have := dx (t+j+2)
  have h := a (t+j+2)
  refine ⟨t+1,y.2,?_⟩
  rw [show t+1+j+2=t+j+2+1 by omega];omega

theorem inheritOdd (hu : 3≤u) (hv : 3≤v) (p : Period X u) (q : Period Y v)
    (dx : Digits 2 X) (dy : Digits 2 Y) (nx : ¬FlatWord X) (a : Reads X A)
    (odd : v%2=1) (w : Views 3 X Y (u+v-2)) : OddGaps Y := by
  intro j n z
  by_cases e : n%2=1
  · exact e
  have t := z.bound (by omega) q
  obtain ⟨i,l,r⟩ := away (by omega) p dx nx a n
  obtain ⟨c,d,h⟩ := w i j
  have ax : Digits 2 (Shift X i) := fun k => dx (i+k)
  have by' : Digits 2 (Shift Y j) := fun k => dy (j+k)
  have read : Reads (Shift X i) (Shift A i) := fun k => a (i+k)
  have g (k) (hi : k≤n) := readHigh ax by' read h (show k+1<u+v-2 by omega)
  have f := pullEven (B:=tilt (Shift A i) c) z.pos (by omega)
    (by rw [g 0 (by omega)];change (Y j : Int)=0;rw [z.start];rfl)
    (by rw [g n (by omega)];change (Y (j+n) : Int)=0;rw [z.stop];rfl)
    (fun k a d => by
      rw [g k (by omega)];change (Y (j+k) : Int)=1;rw [z.mid k a d];rfl)
  have := tiltLower read h (show 0<u+v-2 by omega) l
  have := tiltLower read h (show n+1<u+v-2 by omega) r
  omega

end Ribbon.Farey
