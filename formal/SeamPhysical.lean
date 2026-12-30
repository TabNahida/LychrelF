import SeamWord

namespace DecimalSeam.Bytes
open DecimalStrip (Gate Cell ten W O cut factor)
open Middle (next)
set_option maxHeartbeats 1800000
set_option maxRecDepth 32768
variable {x y j k i n m p t u v d r : Nat}

open DecimalExtension (Sheet Cone Side warning avoids)
open Middle (pair high low)

/-- A fixed-width rectangle with one initial guard zero per step.
The pattern is a proposed sequence of growth factors. -/
structure Run where
  width : Nat
  input : Nat
  length : Nat
  pattern : Nat → Nat

namespace Run

def origin (R : Run) := number R.width R.input
def size (R : Run) := R.width+R.length
def endCode (R : Run) (t : Nat) := if R.pattern t=10 then 6 else 2

def row (R : Run) : Nat → Nat
  | 0 => sums R.width R.input
  | t+1 =>
    let r := guess R.size (row R t) (R.endCode t)
    r.H+r.L

def frame (R : Run) (t : Nat) := guess R.size (R.row t) (R.endCode t)

def tape (R : Run) : Sheet where
  D t := radix (R.endCode t)
  G t j := wire (R.frame t) j
  Q t j := lane (R.row t) j

def link (R : Run) (t : Nat) :=
  test R.size (R.row t) (R.endCode t) (R.row (t+1)) (R.frame t)

def checked (R : Run) :=
  validWord R.width R.input && (List.range R.length).all R.link

def seen (R : Run) (t j z : Nat) :=
  decide (R.tape.D t=radix z ∧ R.tape.G t j=gate z)

variable {R : Run} {z : Nat}

theorem reduce (h : R.checked=true) :
    validWord R.width R.input=true ∧ (List.range R.length).all R.link=true := by
  simpa only [checked,Bool.and_eq_true] using h

theorem row_ok (e : R.checked=true) (l : t<R.length) :
    Valid R.size (R.row t) (R.endCode t) (R.row (t+1)) (R.frame t) :=
  sound (List.all_eq_true.mp (reduce e).2 t (List.mem_range.mpr l))

theorem correct (h : R.checked=true) :
    0<R.origin ∧ W R.origin=R.width ∧ Cone R.origin R.length R.tape := by
  have w : validWord R.width R.input=true := (reduce h).1
  obtain ⟨p,r,_⟩ := sides w
  refine ⟨p,r,fun j _ => start_sums w j,fun t l => (row_ok h l).edge,?_⟩
  intro i l j b
  exact (row_ok h l).cells j (by unfold size; change W (number _ _)+_>j at b; omega)

theorem through (_ : t<R.length) (b : j<R.width) (h : R.checked=true) :
    j<Side R.origin R.length t := by
  obtain ⟨p,v,_⟩ := correct h
  have w := DecimalStrip.room p t
  unfold Side
  omega

theorem identify (h : R.checked=true) (l : t<R.length) (b : j<R.width)
    (e : R.seen t j z=true) : atCut (O R.origin t) j z := by
  have a := correct h
  obtain ⟨m,u⟩ := a.2.2.data a.1 l
  exact ⟨m.symm.trans (of_decide_eq_true e).1,
    (u j (through l b h)).symm.trans (of_decide_eq_true e).2⟩

theorem digits (h : R.checked=true) (l : t<R.length) (b : j<R.width) :
    high ten (O R.origin (t+1)) j=lane (R.frame t).H j ∧
    low ten (O R.origin (t+1)) j=lane (R.frame t).L j := by
  obtain ⟨p,w,c⟩ := correct h
  obtain ⟨d,g⟩ := c.data p l
  have a := (row_ok h l).digits j (by unfold size; omega)
  have m := DecimalStrip.full_cell (DecimalStrip.pos p t) j
  have s := DecimalStrip.room p t
  have r : j<Side R.origin R.length t := through l b h
  have v : j+1<Side R.origin R.length t := by unfold Side; omega
  rw [←d,←g _ r,←g _ v,←c.identify p (by omega : t≤R.length) r] at m
  obtain ⟨_,_,_,ih,il⟩ := a.1
  obtain ⟨u,y,_,b',e⟩ := m
  change lane (R.row t) j + 10*(wire (R.frame t) j).a =
     radix (R.endCode t)*high ten (O R.origin (t+1)) j+(wire (R.frame t) (j+1)).a+9 at b'
  change lane (R.row t) j+(wire (R.frame t) j).c =
    low ten (O R.origin (t+1)) j+10*(wire (R.frame t) (j+1)).c at e
  constructor
  · rcases mode (R.endCode t) with r|r <;> rw [r] at ih b' <;> omega
  omega

end Run

end DecimalSeam.Bytes
