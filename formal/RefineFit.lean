import RefineMatch

namespace DecimalRead.Refinement
open Guard.Budget (ten highEq lowEq hiBound qBound zeros beyond)
open Middle (pair lower upper high low)
set_option maxHeartbeats 2500000
variable {x y j i m d r t h : Nat} {q : Word}

def Fits (q : Word) (x m : Nat) := ∀ i, i<m → q i = pair ten x i

theorem Fits.down_eq (f : Fits q x m) (l : j≤m) : down q j = lower ten x j := by
  induction j with
  | zero => rfl
  | succ j ih => rw [down,f j l,ih (by omega),(lowEq x j).1]

/-- A known zero pair beyond the input absorbs a carry from any deeper cut. -/
theorem Fits.carried (f : Fits q x m) (hx : 0<x) (s : Small q d) (b : h<2) (l : m≤d)
    (w : W x<m) (u : j<m) : carry q d h j = upper ten x j := by
  suffices ∀ r i, i+1+r=m → carry q d h i = upper ten x i from
    this (m-(j+1)) j (by omega)
  intro r
  induction r with
  | zero =>
    intro i a
    have z : W x≤i := by omega
    have c := small_up s b (i:=i+1) (by omega)
    have p : pair ten x i=0 := by
      obtain ⟨l,r⟩ := zeros x i z
      simp only [pair,l,r,Nat.zero_add]
    rw [column q h (by omega),f i (by omega),p,beyond x i z]
    omega
  | succ r ih =>
    intro i a
    rw [column q h (by omega),f i (by omega),ih (i+1) (by omega),(highEq x i hx).1]

theorem Fits.next (f : Fits q x m) (hx : 0<x) (s : Small q d) (b : h<2) (l : m≤d)
    (w : W x<m) (z : r+1=m+G x) : Fits (successor q d h d) (T x) r := by
  intro i u
  have g : G x < 2 := hiBound x 0
  have a : i<m := by omega
  have rightward : right q i = low ten (T x) i := by
    rw [right,f _ a,f.down_eq (by omega)]
    exact (lowEq x i).2.symm
  have leftward : left q d h i = high ten (T x) i := by
    unfold left
    rw [f.carried hx s b l w (by omega)]
    dsimp only
    split
    · rename_i y
      change i<G x at y
      rw [show i=0 by omega]
      exact ((Middle.grows ten x hx).2 (show G x=1 by omega)).symm
    · rename_i y
      have link : upper ten x 0 = G x := rfl
      have t : i-G x+1<m := by omega
      rw [f _ (show i-G x<m by omega),f.carried hx s b l w t,←(highEq x (i-G x) hx).2,
          Nat.sub_add_cancel (by omega)]
  simp only [successor,trim,show i<d by omega,↓reduceIte,leftward,rightward,pair]

theorem small_next (q : Word) (d h : Nat) : Small (successor q d h d) d := by
  intro j l
  simp only [successor,trim,l,↓reduceIte,right,left]
  split <;> omega

end DecimalRead.Refinement
