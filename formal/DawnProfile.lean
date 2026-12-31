import DawnRank
import LookPal
import SpatialClock

namespace DecimalRead.Back
open Guard.Budget (ten highEq lowEq qBound hiBound)
open Middle (pair high low upper lower width next)
set_option maxHeartbeats 8500000
set_option maxRecDepth 8192
variable {a b c d g h x y i j k m n p q r s t u v w : Nat}

def choice (x i : Nat) : Nat → Nat
  | 0 => 0
  | n+1 => pair ten x i / 11 + 2*choice x (i+1) n

theorem special (hx : 0<x) (h : Visit x) (d : G x=1) (i : Nat) :
    pair ten x i = 0 ∨ pair ten x i=11 := by
  by_cases fit : i<W x
  · exact Marker.tall ten (by decide) hx d h fit
  have z := Guard.Budget.zeros x i (show W x≤i by omega)
  left; rw [pair,z.1,z.2]

theorem encodes (hx : 0<x) (h : Visit x) (d : G x=1) (i n : Nat) :
    choice x i n < 2^n ∧ mask n (choice x i n)=key x i n := by
  induction n generalizing i with
  | zero => simp [choice,key,mask]
  | succ n ih =>
    have p := ih (i+1)
    have a := special hx h d i
    rw [choice,mask,key,Nat.pow_succ]
    constructor
    · omega
    rw [show (pair ten x i/11+2*choice x (i+1) n)/2=choice x (i+1) n by omega,p.2]
    omega

theorem constraint (age : 28≤n)
    (hx : 0<x) (h : Visit (O x n)) (d : G (O x n)=1) :
    choice (O x n) 0 8 % 64 = 3 := by
  have p := at_pos hx n
  have u := sumPos p
  have c := special p h d 0
  have s := encodes p h d 0 8
  have t : choice (O x n) 0 8%2=1 := by
    rw [choice]
    unfold A at u
    omega
  let w := choice (O x n) 0 8
  have a : w<256 := s.1
  have q : w%2=1 := t
  have e := extract targets (show w/2<128 by omega)
  rw [show 2*(w/2)+1=w by omega] at e
  have none := earlier hx n 29 (by omega) 8
  simpa [certify,w,s.2,Bool.eq_false_iff.mpr none] using e

def pattern (x : Nat) :=
  pair ten x 0=11 ∧ pair ten x 1=11 ∧ pair ten x 2=0 ∧
  pair ten x 3=0 ∧ pair ten x 4=0 ∧ pair ten x 5=0

theorem pattern_of (hx : 0<x) (h : Visit x) (d : G x=1)
    (e : choice x 0 8 % 64 = 3) : pattern x := by
  have a := special hx h d 0
  have b := special hx h d 1
  have c := special hx h d 2
  have f := special hx h d 3
  have g := special hx h d 4
  have k := special hx h d 5
  simp only [choice, Nat.reduceAdd] at e
  unfold pattern
  omega

def endSix (f : Nat → Nat) := f 0=1 ∧ f 1=2 ∧ f 2=1 ∧ f 3=0 ∧ f 4=0 ∧ f 5=0

theorem suffixSix (e : pattern x) : endSix (low ten (T x)) := by
  have z : lower ten x 0 = 0 := rfl
  have a := lowEq x 0
  have b := lowEq x 1
  have c := lowEq x 2
  have d := lowEq x 3
  have f := lowEq x 4
  have g := lowEq x 5
  obtain ⟨p,q,r,s,t,u⟩ := e
  simp only [Nat.reduceAdd,p,q,r,s,t,u,z] at a b c d f g
  unfold endSix T
  omega

theorem both (hx : 0<x) (age : 28≤n) (h : Visit (O x n)) (e : pattern (O x n)) :
    6≤W (T (O x n)) ∧ endSix (high ten (T (O x n))) ∧ endSix (low ten (T (O x n))) := by
  have u := Spatial.rate hx n
  have v := (Spatial.credit_le (A x)).1
  have w := gain (at_pos hx n)
  have fit : 6 ≤ W (T (O x n)) := by omega
  have s := suffixSix e
  refine ⟨fit,?_,s⟩
  have z := (Guard.pal_iff ten _).mp h
  unfold endSix
  rw [←z 0 (Nat.lt_of_lt_of_le (by decide : 0<6) fit),←z 1 (Nat.lt_of_lt_of_le (by decide : 1<6) fit),←z 2 (Nat.lt_of_lt_of_le (by decide : 2<6) fit),←z 3 (Nat.lt_of_lt_of_le (by decide : 3<6) fit),
      ←z 4 (Nat.lt_of_lt_of_le (by decide : 4<6) fit),←z 5 (Nat.lt_of_lt_of_le (by decide : 5<6) fit)]
  exact s

theorem late (hx : 0<x) (age : 28≤n) (h : Visit (O x n)) (d : G (O x n)=1) :
    pattern (O x n) := pattern_of (at_pos hx n) h d (constraint age hx h d)

theorem late_ends (hx : 0<x) (age : 28≤n) (h : Visit (O x n)) (d : G (O x n)=1) :
    6≤W (T (O x n)) ∧ endSix (high ten (T (O x n))) ∧ endSix (low ten (T (O x n))) :=
  both hx age h (late hx age h d)

end DecimalRead.Back
