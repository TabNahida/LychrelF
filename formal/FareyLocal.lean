import FareyParity

/-! Every independent pair of offsets is available on a short window.
In base three the finite triple argument already excludes both extremes
unless one of the least periods is two. -/
namespace Ribbon.Farey
open Overlap
set_option maxHeartbeats 5500000

variable {b u v m n i j : Nat} {X Y : Word} {c d : Nat → Bool}

def Views (b : Nat) (X Y : Word) (n : Nat) :=
  ∀ i j, ∃ c d, Segment b (Shift X i) (Shift Y j) c d n

theorem shiftRem (p : Period X u) (i : Nat) : Shift X (i%u)=Shift X i := by
  funext j
  unfold Shift
  rw [←periodic_mod p (i%u+j),Nat.mod_add_mod,periodic_mod p]

theorem views (hu : 0<u) (hv : 0<v) (cop : Nat.Coprime u v)
    (p : Period X u) (q : Period Y v) (h : Segment b X Y c d m) (hm : u*v+n≤m+1) :
    Views b X Y n := by
  let R := fun i j => ∃ a f, Segment b (Shift X i) (Shift Y j) a f n
  have a : Period (fun i => i%u) u := fun i => Nat.add_mod_right i u
  have z : Period (fun i => i%v) v := fun i => Nat.add_mod_right i v
  have s (i) (hi : i<u*v) : R (i%u) (i%v) := by
    unfold R
    rw [shiftRem p,shiftRem q]
    exact ⟨fun j => c (i+j),fun j => d (i+j),fun j hj => h (i+j) (by omega)⟩
  intro i j
  have t : R (i%u) (j%v) := every (R:=R) hu hv cop a z s i j
  unfold R at t
  rwa [shiftRem p,shiftRem q] at t

def backWord (X : Word) (u m i : Nat) := X (m+(u-1)-i%u)

theorem backAt (hu : 0<u) (p : Period X u) (hi : i<m) :
    backWord X u m i=X (m-1-i) := by
  have := Nat.mod_lt i hu
  have := Nat.mod_add_div i u
  unfold backWord
  rw [show m+(u-1)-i%u=m-1-i+u*(i/u+1) by rw [Nat.mul_succ];omega,Window.congruent p]

theorem backPeriod (hu : 0<u) (p : Primitive X u) (m : Nat) :
    Primitive (backWord X u m) u := by
  refine ⟨fun i => by unfold backWord;rw [Nat.add_mod_right],?_⟩
  intro t e
  apply p.2
  intro j
  let k := j+t+1
  let w := m+u*k
  have le : j+t<w := by
    have := Nat.mul_le_mul_right k hu
    rw [Nat.one_mul] at this;unfold w k at *;omega
  have eq : backWord X u m=backWord X u w := by
    funext a
    have := Nat.mod_lt a hu
    unfold backWord w
    rw [show m+u*k+(u-1)-a%u=m+(u-1)-a%u+u*k by omega,Window.congruent p.1]
  rw [eq] at e
  have a := e (w-1-(j+t))
  rw [backAt hu p.1 (by omega),backAt hu p.1 (by omega),
      show w-1-(w-1-(j+t)+t)=j by omega,show w-1-(w-1-(j+t))=j+t by omega] at a
  exact a.symm

theorem Can.reverse (hu : 0<u) (hv : 0<v) (h : Can b u v m) : Can b v u m := by
  obtain ⟨L,H,c,d,dx,dy,x,y,w⟩ := h
  refine ⟨backWord H v m,backWord L u m,fun i => d (m-i),fun i => c (m-i),
    fun _ => dy _,fun _ => dx _,backPeriod hv y m,backPeriod hu x m,?_⟩
  intro i hi
  obtain ⟨g,l,r⟩ := w (m-1-i) (by omega)
  unfold Column at *
  simp only [backAt hv y.1 hi,backAt hu x.1 hi,
    show m-(i+1)=m-1-i by omega]
  rw [show m-1-i+1=m-i by omega] at g l r
  exact ⟨g.symm,by omega,by omega⟩

theorem complement (hb : 2≤b) (dx : Digits b X) (dy : Digits b Y) (h : Segment b X Y c d m) :
    Segment b (bar b X) (bar b Y) (fun i => !(c i)) (fun i => !(d i)) m := by
  intro i hi
  have := dx i
  have := dy i
  obtain ⟨e,a,f⟩ := h i hi
  unfold Column at e
  unfold Column bar
  cases ec : c i <;> cases ed : d i <;> cases eg : c (i+1) <;> cases ef : d (i+1) <;>
    simp [ec,ed,eg,ef] at e a f ⊢ <;> omega

theorem barPrim (dx : Digits b X) (p : Primitive X u) : Primitive (bar b X) u := by
  refine ⟨bar_period b p.1,?_⟩
  intro t h
  apply p.2
  intro i
  have z := h i
  unfold bar at z
  have := dx i;have := dx (i+t);omega

theorem noAlt (hu : 3≤u) (p : Primitive X u) (dx : Digits 3 X)
    (h : Within X alternating) : False := by
  have a (i : Nat) := alternates dx h i
  have e : Period X 2 := by
    intro i
    have t := a (i+1)
    rw [show i+1+1=i+2 by omega] at t
    have := a i;omega
  have := Nat.le_of_dvd (by decide : 0<2) (p.2 2 e)
  omega

theorem noExtreme (hu : 3≤u) (hv : 3≤v) (cop : Nat.Coprime u v)
    (px : Primitive X u) (py : Primitive Y v) (dx : Digits 3 X) (dy : Digits 3 Y)
    (x : ∃ i, X i=0) (y : ∃ i, Y i=0) (h : Windows X Y (u+v-2)) : False := by
  have nx := px.varied (by omega)
  have ny := py.varied (by omega)
  have t := catalogue (by omega) (by omega) px.1 py.1 dx dy nx ny x y (h.cut (by omega))
  rcases t with a|a|⟨a,d⟩|⟨a,d⟩|⟨a,d⟩
  · exact noAlt hu px dx a
  · exact noAlt hv py dy a
  · exact even_both (by omega) (by omega) cop px.1 py.1 nx ny
      (double4 (rotating4 dx a)) (double4 (rotating4 dy d))
  · exact noPulse (by omega) (by omega) cop px.1 py.1 dx dy nx ny (h.cut (by omega)) a d
  exact noPulse (by omega) (by omega) cop (bar_period 3 px.1) (bar_period 3 py.1)
    (bar_digits (by decide) X) (bar_digits (by decide) Y) (bar_var dx nx) (bar_var dy ny)
    ((h.flip dx dy).cut (by omega)) (Ribbon.turn dx a) (Ribbon.turn dy d)

theorem threeLetters (hu : 3≤u) (hv : 3≤v) (cop : Nat.Coprime u v)
    (px : Primitive X u) (py : Primitive Y v) (dx : Digits 3 X) (dy : Digits 3 Y)
    (h : Segment 3 X Y c d m) (hm : u*v+u+v≤m+3) : Consecutive X Y := by
  have all : Windows Y (bar 3 X) (v+u-2) := by
    intro i j
    obtain ⟨a,f,w⟩ := views (by omega) (by omega) cop px.1 py.1 h
      (show u*v+(v+u-2)≤m+1 by omega) j i
    exact ⟨fun k => state (a k) (f k),fun k t =>
      Line.of_column (by decide) (dx (j+k)) (w k t).1 (w k t).2⟩
  have bx := barPrim dx px
  have abs (i j) : X i≤Y j+1 ∧ Y j≤X i+1 := by
    have := dx i
    have := dy j
    by_cases a : Y j=0 ∧ X i=2
    · exact (noExtreme hv hu cop.symm py bx dy (bar_digits (by decide) X)
        ⟨j,a.1⟩ ⟨i,by unfold bar;omega⟩ all).elim
    by_cases e : X i=0 ∧ Y j=2
    · exact (noExtreme hv hu cop.symm (barPrim dy py) (barPrim (bar_digits (by decide) X) bx)
        (bar_digits (by decide) Y) (bar_digits (by decide) (bar 3 X))
        ⟨j,by unfold bar;omega⟩ ⟨i,by unfold bar;omega⟩
        (all.flip dy (bar_digits (by decide) X))).elim
    omega
  obtain ⟨k,l,r,_⟩ := variation dx dy (px.varied (by omega)) (py.varied (by omega)) abs
  exact ⟨k,l,r⟩

end Ribbon.Farey
