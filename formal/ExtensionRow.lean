import DecimalPanel
import StripPadded

namespace DecimalExtension
open DecimalStrip (Gate Cell ten W O cut factor)
open DecimalPanel (Fits first gain)
open Middle (pair high low upper lower next)
set_option maxHeartbeats 1400000
variable {x i j k t n m a b r d h l q v u : Nat}
variable {s e : Gate} {G : Nat → Gate} {p : Nat → Nat}

/-- Undo the digit shift in a growing row. The offset in Gate stores a+1. -/
def HighBit (d : Nat) (s : Gate) (h v : Nat) :=
  v≤1 ∧ s.a+v=1+gain d*h

theorem bit (mode : d=1 ∨ d=10) (lft : s.good d) (rgt : e.good d)
    (law : Cell d s e q h l) : ∃ v, HighBit d s h v := by
  obtain ⟨a,_⟩ := lft
  obtain ⟨b,_⟩ := rgt
  obtain ⟨c,_,_,f,_⟩ := law
  refine ⟨1+gain d*h-s.a,?_⟩
  rcases mode with rfl|rfl <;> simp [HighBit,gain] <;> omega

theorem zero (mode : d=1 ∨ d=10) (law : Cell d s e 0 h l)
    (u : HighBit d s h v) : v=0 := by
  obtain ⟨_,_,_,f,_⟩ := law
  obtain ⟨_,a⟩ := u
  rcases mode with rfl|rfl <;> simp [gain] at a <;> omega

theorem earlier (mode : d=1 ∨ d=10) (law : Cell d s e (pair ten x j) h l)
    (u : HighBit d s h v) (nn : HighBit d e q (upper ten x (j+1)))
    (b : q≤9) (pos : 0<x) : v=upper ten x j := by
  have w := Middle.full_high ten pos j
  have z : high ten (next 10 x) (j+upper ten x 0) < 10 := Middle.small ten _ _
  obtain ⟨_,_,_,f,_⟩ := law
  obtain ⟨_,a⟩ := u
  obtain ⟨_,c⟩ := nn
  rcases mode with rfl|rfl <;> simp [gain] at a c <;> omega

/-- A row has one or more prescribed input zeros after the full word.
There is no condition on the right-hand gate. -/
structure Row (x m d : Nat) (G : Nat → Gate) (p : Nat → Nat) : Prop where
  pad : W x < m
  start : G 0=first
  leading : (G 1).a ≤ pair ten x 0
  fit : ∀ j, j<m → Fits ⟨d,G j,G (j+1)⟩ (pair ten x j) (p j)

theorem Row.bits (pos : 0<x) (f : Row x m d G p) {j h u : Nat} (l : j<m)
    (law : Cell d (G j) (G (j+1)) (pair ten x j) h u) :
    HighBit d (G j) h (upper ten x j) := by
  obtain ⟨a,b,c,_⟩ := f.fit j l
  obtain ⟨v,hv⟩ := bit a b c law
  by_cases z : W x ≤ j
  · rw [Middle.pair_past ten z] at law
    rw [Middle.upper_past ten z,←zero a law hv]
    exact hv
  have r : j+1<m := by have := f.pad;omega
  obtain ⟨_,_,_,hi,lo,g,_⟩ := f.fit (j+1) r
  have w := Row.bits pos f r g
  rw [← earlier a law hv w g.2.1 pos]
  exact hv
termination_by m-j
decreasing_by omega

theorem Row.mode (pos : 0<x) (f : Row x m d G p) : d=factor x := by
  have z : 0<m := by have := f.pad;omega
  obtain ⟨a,_,_,h,l,r,_⟩ := f.fit 0 z
  have k := (f.bits pos z r).2
  have y : pair ten x 0+10*(G 0).a = d*h+(G 1).a+9 := r.2.2.2.1
  rw [f.start] at k y
  have w := f.leading
  have b := Middle.bit ten (n:=x) (j:=0)
  change d=1 ∨ d=10 at a
  rcases a with rfl|rfl <;> simp [factor,first,gain] at k y ⊢ <;> omega

theorem real_bit (x j : Nat) :
    HighBit (factor x) (cut x j) (high ten (next 10 x) j) (upper ten x j) := by
  have a := Middle.bit ten (n:=x) (j:=j)
  unfold HighBit cut factor gain
  dsimp only
  split <;> simp <;> omega

theorem Row.low (pos : 0<x) (f : Row x m (factor x) G p) (l : j≤m) :
    (G j).c=(cut x j).c := by
  induction j with
  | zero => rw [f.start,DecimalPanel.left_edge pos]
  | succ j ih =>
    obtain ⟨_,_,_,_,_,r,_⟩ := f.fit j l
    have a := DecimalStrip.full_cell pos j
    exact (DecimalStrip.unique_low r.2.2.2.2 (by rw [ih (by omega)];exact a.2.2.2.2)
      r.2.2.1 a.2.2.1).1

theorem Row.restore (pos : 0<x) (f : Row x m (factor x) G p) (l : j<m) :
    G j=cut x j := by
  apply DecimalStrip.equal_gate _ (f.low pos (by omega))
  obtain ⟨_,_,_,h,_,r,_⟩ := f.fit j l
  have y := (f.bits pos l r).2
  have b := (real_bit x j).2
  rcases DecimalStrip.factor_cases x with u|u
  · rw [u,show gain 1=0 by decide] at y b
    omega
  cases j with
  | zero => rw [f.start,DecimalPanel.left_edge pos]
  | succ j =>
    have lt : j<m := by omega
    obtain ⟨_,_,_,a,_,w,_⟩ := f.fit j lt
    have q := (f.bits pos lt w).2
    have t := (real_bit x j).2
    have c := (DecimalStrip.full_cell pos j).2.2.2.1
    have h : pair ten x j+10*(G j).a=factor x*a+(G (j+1)).a+9 := w.2.2.2.1
    rw [u] at c h q t
    rw [show gain 10=1 by decide] at q t
    omega

theorem Row.output (pos : 0<x) (f : Row x m (factor x) G p) (l : j+1<m) :
    p j=pair ten (next 10 x) j := by
  have lt : j<m := by omega
  obtain ⟨_,_,_,hi,lo,w,h⟩ := f.fit j lt
  have a : Cell (factor x) (G j) (G (j+1)) (pair ten x j) hi lo := w
  rw [f.restore pos lt,f.restore pos l] at a
  obtain ⟨_,_,_,e,u⟩ := a
  obtain ⟨_,_,_,s,t⟩ := DecimalStrip.full_cell pos j
  rw [h]
  unfold pair at *
  rcases DecimalStrip.factor_cases x with k|k <;> rw [k] at e s <;> omega

/-- At a gain the high digit sits in the current gate. No extra
right-hand cell is needed, even at the end of a finite rectangle. -/
theorem Row.output_gain (pos : 0<x) (f : Row x m (factor x) G p)
    (grow : factor x=10) (l : j<m) : p j=pair ten (next 10 x) j := by
  obtain ⟨_,_,_,hi,lo,w,h⟩ := f.fit j l
  have v := (f.bits pos l w).2
  have b := (real_bit x j).2
  have u := w.2.2.2.2
  have s := (DecimalStrip.full_cell pos j).2.2.2.2
  have y := w.2.2.1
  have r : Middle.low ten (next 10 x) j<10 := Middle.small ten _ _
  rw [f.restore pos l,grow,show gain 10=1 by decide] at v
  rw [grow,show gain 10=1 by decide] at b
  change pair ten x j+(G j).c=lo+10*(G (j+1)).c at u
  rw [f.restore pos l] at u
  rw [h]
  unfold pair at *
  omega

end DecimalExtension
