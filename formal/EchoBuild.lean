import EchoZeros

namespace DecimalEcho
open Guard.Budget (ten highEq lowEq qBound hiBound)
open Middle (pair high low upper lower width next)
set_option maxHeartbeats 2000000
set_option maxRecDepth 8192
variable {a b c d g h x y i j k m n p q r s t u v w : Nat}

open DecimalRead (A B C T O H L W G Same at_pos pos gain)
open Ordinary (rev)

open Coded (Word digits value lead)
open Middle (atPos)

/-- Positions count from the units end. -/
theorem digits_of (d : Nat) (f : Nat → Nat) (len : 0<d) (first : 0<f (d-1))
    (small : ∀ j, f j < 10) :
    ∃ n, 0<n ∧ W n=d ∧ ∀ j, j<d → low ten n j=f j ∧ high ten n j=f (d-1-j) := by
  let u : Word 10 := List.ofFn fun i : Fin d => ⟨f i,small _⟩
  have sz : u.length=d := by simp [u]
  have atLow (i : Nat) (hi : i < d) : atPos u i=f i := by simp [atPos,u,hi]
  have atHigh (i : Nat) (hi : i < d) : atPos u.reverse i=f (d-1-i) := by
    rw [Middle.reflected _ (by omega),sz,atLow _ (by omega)]
  have h : 0<lead u.reverse := by
    have eq : atPos u.reverse 0=lead u.reverse := by cases u.reverse <;> rfl
    rw [←eq,atHigh 0 len,Nat.sub_zero]
    exact first
  have ok := Coded.correct ten _ h
  refine ⟨value u.reverse,by have := ok.1; rw [List.length_reverse] at this; omega,?_,?_⟩
  · rw [W,width,ok.2,List.reverse_reverse,sz]
  intro j hj
  rw [low,high,ok.2,List.reverse_reverse]
  exact ⟨atLow j hj,atHigh j hj⟩

/-- Put the reference word at both ends, then k zeros on each side of
an m-digit centre. The function f is indexed from the low end of the centre. -/
def splice (x k m : Nat) (f : Nat → Nat) (i : Nat) : Nat :=
  if i < W x then low ten x i
  else if i < W x+k then 0
  else if i < W x+k+m then f (i-(W x+k))
  else if i < W x+2*k+m then 0
  else high ten x (2*(W x+k)+m-1-i)

theorem make (p : 0<x) (k m : Nat) (f : Nat → Nat) (small : ∀ j, f j < 10) :
    ∃ n, 0<n ∧ W n=2*(W x+k)+m ∧ Guard.Copies ten n x k ∧
      ∀ j, j<m → low ten n (W x+k+j)=f j ∧ high ten n (W x+k+j)=f (m-1-j) := by
  have l : 0<W x := Middle.width_pos ten p
  let d := 2*(W x+k)+m
  have len : 0<d := by unfold d; omega
  have head : 0 < splice x k m f (d-1) := by
    unfold splice d
    rw [ite_eq_right (by omega),ite_eq_right (by omega),ite_eq_right (by omega),
      ite_eq_right (by omega),Nat.sub_self]
    exact Middle.leading ten p
  have u (j : Nat) : splice x k m f j < 10 := by
    unfold splice
    split
    · exact Middle.small ten _ _
    split
    · decide
    split
    · exact small _
    split
    · decide
    exact Middle.small ten _ _
  obtain ⟨n,pn,sz,dig⟩ := digits_of d _ len head u
  unfold d at sz dig
  refine ⟨n,pn,sz,⟨p,?_,?_,?_⟩,?_⟩
  · change W x+k ≤ W n; omega
  · intro i hi
    change i < W x at hi
    have a := dig i (by omega)
    rw [a.1,a.2,splice,splice]
    rw [ite_eq_left hi,ite_eq_right (by omega),ite_eq_right (by omega),ite_eq_right (by omega),
      ite_eq_right (by omega),show 2*(W x+k)+m-1-(2*(W x+k)+m-1-i)=i by omega]
    exact ⟨rfl,rfl⟩
  · intro i lo hi
    change W x ≤ i at lo
    change i < W x+k at hi
    have a := dig i (by omega)
    rw [pair,a.1,a.2,splice,splice]
    rw [ite_eq_right (by omega),ite_eq_left hi,ite_eq_right (by omega),ite_eq_right (by omega),
      ite_eq_right (by omega),ite_eq_left (by omega)]
  intro j hj
  have a := dig (W x+k+j) (by omega)
  rw [a.1,a.2,splice,splice]
  rw [ite_eq_right (by omega),ite_eq_right (by omega),ite_eq_left (by omega),
    ite_eq_right (by omega),ite_eq_right (by omega),ite_eq_left (by omega),
    Nat.add_sub_cancel_left,show 2*(W x+k)+m-1-(W x+k+j)-(W x+k)=m-1-j by omega]
  exact ⟨rfl,rfl⟩

end DecimalEcho
