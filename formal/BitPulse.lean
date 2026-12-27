import BitOdd

/-! A uniform binary witness for every high period 3 mod 6.
The high block is 100 followed by copies of 101010. -/
namespace Ribbon.Binary
open Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 4096

variable {v j : Nat}

def letter (j : Nat) := if j=0 then 1 else if j=1 then 0 else j%2

def middle (r x : Nat) : Nat :=
  (if x=0 then [1,2,1,0,1,1] else [3,2,2,2,1,2])[r]?.getD 0

def point (j x : Nat) := if j=0 then 2*x else if j=1 then 1 else middle (j%6) x

def Link (j k : Nat) := ∀ x : Fin 2, point j x<4 ∧
    go x (letter j) (point j x)=point k (1-x.val)

theorem wrapIndex (h : v%6=3) (i : Nat) : Link (i%v) ((i+1)%v) := by
  have pos : 0<v := by omega
  rw [←Nat.mod_add_mod]
  let j := i%v
  have small : j<v := Nat.mod_lt _ pos
  change Link j ((j+1)%v)
  by_cases e : j+1=v
  · rw [e,Nat.mod_self]
    unfold Link
    rw [show letter j=0 by simp [letter,show j≠0 by omega,show j≠1 by omega];omega]
    intro x
    have w : point j x=point 2 x := by
      simp [point,show j≠0 by omega,show j≠1 by omega,show j%6=2 by omega]
    rw [w]
    exact (show ∀ x : Fin 2,point 2 x<4 ∧ go x 0 (point 2 x)=point 0 (1-x.val) by decide) x
  rw [Nat.mod_eq_of_lt (by omega : j+1<v)]
  by_cases a : j=0
  · rw [a];unfold Link;decide
  by_cases b : j=1
  · rw [b];unfold Link;decide
  have rule : ∀ r : Fin 6,∀ x : Fin 2,middle r x<4 ∧
      go x (r.val%2) (middle r x)=middle ((r.val+1)%6) (1-x.val) := by decide +kernel
  intro x
  simp only [point,letter,ite_eq_right a,ite_eq_right b,ite_eq_right (by omega : j+1≠0),
    ite_eq_right (by omega : j+1≠1)]
  have k := rule ⟨j%6,by omega⟩ x
  dsimp only at k
  rwa [Nat.mod_add_mod,show j%6%2=j%2 by omega] at k

def low (p : Nat) := decide (2≤p)
def high (p : Nat) := decide (p%2=1)

theorem column : ∀ x y : Fin 2,∀ p : State,go x y p<4 →
    Step x y (low p) (high p) (low (go x y p)) (high (go x y p)) := by
  unfold Step Column;decide +kernel

def pulse (v : Nat) : Word := fun i => letter (i%v)

theorem digit (v) : Digits 2 (pulse v) := by
  intro i;unfold pulse letter;split <;> first | decide | (split <;> omega)

theorem primitive (h : v%6=3) : Primitive (pulse v) v := by
  have pos : 0<v := by omega
  have pair (i) : pulse v i=0 ∧ pulse v (i+1)=0 ↔ i%v=1 := by
    unfold pulse
    rw [←Nat.mod_add_mod]
    have z := Nat.mod_lt i pos
    by_cases e : i%v+1=v
    · rw [e,Nat.mod_self];unfold letter;(repeat' split) <;> omega
    rw [Nat.mod_eq_of_lt (by omega : i%v+1<v)]
    unfold letter;(repeat' split) <;> omega
  constructor
  · intro i;unfold pulse;rw [Nat.add_mod_right]
  intro t p
  have e := (pair 1).mpr (Nat.mod_eq_of_lt (by omega))
  have l : (1+t)%v=1 := by
    apply (pair _).mp
    rw [p,show 1+t+1=1+1+t by omega,p]
    exact e
  rw [Nat.add_comm,←Nat.mod_add_mod] at l
  have z := Nat.mod_lt t pos
  by_cases c : t%v+1=v
  · rw [c,Nat.mod_self] at l;contradiction
  rw [Nat.mod_eq_of_lt (by omega : t%v+1<v)] at l
  exact Nat.dvd_of_mod_eq_zero (by omega)

theorem examplePair (h : v%6=3) : Realizable 2 2 v := by
  let X : Word := fun i => i%2
  let P := fun i => point (i%v) (X i)
  have dx : Digits 2 X := fun i => Nat.mod_lt _ (by decide)
  have px : Primitive X 2 := by
    refine ⟨fun i => Nat.add_mod_right i 2,?_⟩
    intro t p;have k := p 0;unfold X at k;rw [Nat.zero_add] at k
    exact Nat.dvd_of_mod_eq_zero k
  have hop (i) : P i<4 ∧ go (X i) (pulse v i) (P i)=P (i+1) := by
    have g := wrapIndex h i ⟨_,dx i⟩
    have e : 1-X i=X (i+1) := by unfold X;omega
    dsimp only at g;rw [e] at g;exact g
  refine ⟨X,pulse v,dx,digit v,px,primitive h,fun i => low (P i),fun i => high (P i),?_⟩
  intro i
  have e := column ⟨_,dx i⟩ ⟨_,digit v i⟩ ⟨_,(hop i).1⟩
    (by rw [(hop i).2];exact (hop (i+1)).1)
  dsimp only at e
  rw [(hop i).2] at e;exact e

#print axioms examplePair
end Ribbon.Binary
