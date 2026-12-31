import DeficitFinite

namespace DecimalRead.Deficit
open Guard.Budget (ten highEq lowEq qBound hiBound)
open Middle (pair high low upper lower width next)
set_option maxHeartbeats 1600000
set_option maxRecDepth 8192
variable {a b c d g h x y i j k m n p q r s t u v w : Nat}

/-- No upper bound on the period or input width. -/
theorem oneDeficit (hx : 0<x) (hp : 13≤p) (r : Repeats G x 0 p)
    (w : 2*W (O x p) + 1=2*W x+p) :
    ∃ i, i<p ∧ Repeats G (O x i) 0 p ∧ OneTurn (O x i) p := by
  have h : cycle x p (2*p+8) := fun i _ => r i (by omega)
  obtain ⟨i,lt,v⟩ := finiteShape hx hp h (by omega) w
  exact ⟨i,lt,after r i,v⟩

theorem freeBlock (hx : 0<x) (h : run x 12=0) : G x+G (T x)=1 := by
  have a := twelve hx h
  have b := gate hx
  have c := gate (pos hx)
  have e := stepA hx
  have m := hiBound x 1
  have n := hiBound (T x) 1
  unfold one top at e
  unfold up at b c e
  split at e <;> omega

theorem zeroDeficit (hx : 0<x) (hp : 0<p) (r : Repeats G x 0 p)
    (w : 2*W (O x p)=2*W x+p) (t : Nat) :
    G (O x t)+G (O x (t+1))=1 := by
  have h := count hx r
  have z (i : Nat) : tax (O x i) = 0 := by
    apply none (x:=O x i) (n:=p) (by rw [rotate hx r i];omega) 0 hp
  apply freeBlock (at_pos hx t)
  apply allZero
  intro i _
  rw [shift]
  exact z _

end DecimalRead.Deficit
