import RibbonCore

/-! Nonconstant words force the extreme output pair. In base four both
would then have period four. Larger bases fail one column after it. -/
namespace Ribbon
open Overlap
set_option maxHeartbeats 8000000
variable {b x y u v : Nat} {p r : State} {X Y : Word}

theorem variation (_dx : Digits b X) (_dy : Digits b Y)
    (nx : ¬FlatWord X) (ny : ¬FlatWord Y)
    (h : ∀ i j, X i≤Y j+1 ∧ Y j≤X i+1) :
    ∃ a, (∀ i, X i=a ∨ X i=a+1) ∧ (∀ j, Y j=a ∨ Y j=a+1) ∧
      (∃ i, X i=a) ∧ (∃ i, X i=a+1) := by
  obtain ⟨i,e⟩ := differs nx
  let a := min (X i) (X (i+1))
  have f (j) : Y j=a ∨ Y j=a+1 := by
    have := h i j
    have := h (i+1) j
    unfold a
    omega
  obtain ⟨j,g⟩ := differs ny
  have l := f j
  have r := f (j+1)
  have w (t) : X t=a ∨ X t=a+1 := by
    have := h t j
    have := h t (j+1)
    omega
  refine ⟨a,w,f,?_,?_⟩
  · by_cases hi : X i=a
    · exact ⟨i,hi⟩
    · exact ⟨i+1,by have := w i; have := w (i+1);omega⟩
  · by_cases hi : X i=a+1
    · exact ⟨i,hi⟩
    · exact ⟨i+1,by have := w i; have := w (i+1);omega⟩

theorem extreme (hb : 3≤b) (hu : 0<u) (cop : Nat.Coprime u v)
    (px : Period X u) (py : Period Y v) (dx : Digits b X) (dy : Digits b Y)
    (nx : ¬FlatWord X) (ny : ¬FlatWord Y) (h : Free b X Y) :
    ((∃ i, X i=0) ∧ ∃ j, Y j=0) ∨
      ((∃ i, bar b X i=0) ∧ ∃ j, bar b Y j=0) := by
  apply Classical.byContradiction
  intro f
  have out := h.out (by omega) dy
  have g (i j) : X i≤bar b Y j+1 ∧ bar b Y j≤X i+1 := by
    have n := close hb (bar_digits (by omega) Y j) (dx i) (out.near j i)
    have low : ¬(X i=0 ∧ Y j=0) := fun h => f (.inl ⟨⟨_,h.1⟩,_,h.2⟩)
    have high : ¬(bar b X i=0 ∧ bar b Y j=0) := fun h => f (.inr ⟨⟨_,h.1⟩,_,h.2⟩)
    have := dx i
    have := dy j
    unfold bar at *
    omega
  obtain ⟨a,l,r,i,j⟩ := variation dx (bar_digits (by omega) Y) nx (bar_var dy ny) g
  exact (noOrdinary hb hu cop (bar_period b py) px out r l i j).elim

theorem state_zero (p : State) : p=0 ↔ p.val=0 :=
  ⟨fun e => by rw [e];rfl, fun e => Fin.ext e⟩

theorem Line.kind (h : Line b x y p r) :
    x+y=0 ∧ p=0 ∨ (x+y+2≥b ∧ x+y≤b) ∨ (x+y+2≥2*b ∧ up p=1) := by
  rw [state_zero]
  have := upBit p
  have := downBit p
  have := downBit r
  have := upBit r
  have f := h.1
  have := code p
  rcases show up p+down r=0 ∨ up p+down r=1 ∨ up p+down r=2 by omega with e|e|e <;>
    rw [e] at f <;> simp only [Nat.mul_zero,Nat.mul_one,Nat.mul_two] at f <;> omega

theorem Line.zero (hb : 3≤b) (h : Line b 0 0 p r) : p=0 ∧ r=0 := by
  rw [state_zero,state_zero]
  have f := h.1
  have := code p
  have := code r
  have := upBit p
  have := upBit r
  have := downBit p
  have := downBit r
  rcases show up p+down r=0 ∨ up p+down r=1 ∨ up p+down r=2 by omega with e|e|e <;>
    rw [e] at f <;> simp only [Nat.mul_zero,Nat.mul_one,Nat.mul_two] at f <;> omega

theorem Free.near (h : Free b X Y) (i j) : ∃ p r, Line b (X i) (Y j) p r := by
  obtain ⟨w,h⟩ := h i j
  exact ⟨_,_,h 0⟩

theorem splitOff (hb : 4≤b) (hu : 0<u) (hv : 0<v) (px : Period X u) (py : Period Y v)
    (nx : ¬FlatWord X) (ny : ¬FlatWord Y) (h : Free b X Y)
    (xx : ∃ i, X i=0) (yy : ∃ i, Y i=0) : b=4 ∧ (∃ i,X i=2) ∧ ∃ i,Y i=2 := by
  obtain ⟨i,e,a⟩ := zero_exit hu px nx xx
  obtain ⟨j,f,b'⟩ := zero_exit hv py ny yy
  obtain ⟨_,_,x⟩ := h.near (i+1) j
  obtain ⟨_,_,y⟩ := h.near i (j+1)
  obtain ⟨w,g⟩ := h i j
  have l : Line b 0 0 (w 0) (w 1) := by simpa [Shift,e,f] using g 0
  have r : Line b (X (i+1)) (Y (j+1)) 0 (w 2) := by rw [←(l.zero (by omega)).2];exact g 1
  have t := r.kind
  rw [show up 0=0 by decide] at t
  have := x.kind
  have := y.kind
  exact ⟨by omega,⟨i+1,by omega⟩,⟨j+1,by omega⟩⟩

theorem even_period (hu : 0<u) (px : Period X u) (nx : ¬FlatWord X) (a : Period X 8) :
    2 ∣ u := by
  apply Classical.byContradiction
  intro g
  have l : Nat.Coprime u 2 := by
    rw [Nat.coprime_iff_gcd_eq_one,Nat.gcd_comm,Nat.gcd_rec,show u%2=1 by omega]
    decide
  have w : Nat.Coprime u 8 := (l.mul_right l).mul_right l
  apply nx
  exact cover hu w (P:=fun i => X i=X 0) (fun i => by rw [px]) 0 rfl
    (fun i h => (a i).trans h)

theorem even_both (hu : 0<u) (hv : 0<v) (cop : Nat.Coprime u v)
    (px : Period X u) (py : Period Y v) (nx : ¬FlatWord X) (ny : ¬FlatWord Y)
    (a : Period X 8) (b : Period Y 8) : False := by
  have e := Nat.dvd_gcd (even_period hu px nx a) (even_period hv py ny b)
  rw [cop.gcd_eq_one] at e
  omega

theorem double4 (a : Period X 4) : Period X 8 := fun i => (a (i+4)).trans (a i)

theorem force4 (hu : 0<u) (px : Period X u) (nx : ¬FlatWord X)
    (a : ∀ i, X i=0 ∨ X i=2) (y0 : ∃ i,Y i=0) (y2 : ∃ i,Y i=2)
    (h : ∀ i j, X i≠Y j → X (i+2)=Y (j+2)) : Period X 4 := by
  have next (i j) (e : X i=X j) : X (i+2)=X (j+2) := by
    obtain ⟨p,f⟩ := y0
    obtain ⟨q,g⟩ := y2
    obtain ⟨t,l⟩ : ∃ t, X i≠Y t := by
      rcases a i with u|u
      · exact ⟨q,by omega⟩
      · exact ⟨p,by omega⟩
    exact (h i t l).trans (h j t (by omega)).symm
  intro i
  by_cases e : X i=X (i+2)
  · exact (next i (i+2) e).symm.trans e.symm
  apply Classical.byContradiction
  intro f
  have y (j) : X (j+2)=X (i+2) := by
    have := a i
    have := a (i+2)
    have := a (i+4)
    have := a j
    rcases show X j=X i ∨ X j=X (i+2) by omega with a|a
    · exact next _ _ a
    · exact (next _ _ a).trans (show X (i+4)=X (i+2) by omega)
  have z (j) : X j=X (i+2) := by
    rw [←px j,←px (j+u),show j+u+u=j+(u+u-2)+2 by omega]
    exact y _
  exact nx fun j => (z j).trans (z 0).symm

theorem large (hb : 4≤b) (hu : 0<u) (hv : 0<v) (cop : Nat.Coprime u v)
    (px : Period X u) (py : Period Y v) (dx : Digits b X) (dy : Digits b Y)
    (nx : ¬FlatWord X) (ny : ¬FlatWord Y) (h : Free b X Y)
    (xx : ∃ i, X i=0) (yy : ∃ i, Y i=0) : False := by
  obtain ⟨rfl,x2,y2⟩ := splitOff hb hu hv px py nx ny h xx yy
  have a (i) : X i=0 ∨ X i=2 := by
    obtain ⟨p,e⟩ := yy
    obtain ⟨q,f⟩ := y2
    obtain ⟨_,_,r⟩ := h.near i p
    obtain ⟨_,_,s⟩ := h.near i q
    have := dx i
    have := r.kind
    have := s.kind
    omega
  have b' (i) : Y i=0 ∨ Y i=2 := by
    obtain ⟨p,e⟩ := xx
    obtain ⟨q,f⟩ := x2
    obtain ⟨_,_,r⟩ := h.near p i
    obtain ⟨_,_,s⟩ := h.near q i
    have := dy i
    have := r.kind
    have := s.kind
    omega
  have g (i j) (e : X i≠Y j) : X (i+2)=Y (j+2) := by
    obtain ⟨w,l⟩ := h i j
    have s := (l 0).1
    have t := (l 1).1
    have z := (l 2).1
    simp only [Shift,Nat.add_zero, show 0+1=1 by decide, show 1+1=2 by decide, show 2+1=3 by decide] at s t z
    have := a i
    have := a (i+1)
    have := a (i+2)
    have := b' j
    have := b' (j+1)
    have := b' (j+2)
    have := upBit (w 0)
    have := upBit (w 1)
    have := upBit (w 2)
    have := upBit (w 3)
    have := downBit (w 0)
    have := downBit (w 1)
    have := downBit (w 2)
    have := downBit (w 3)
    have f : up (w 1)=1 := by
      rcases show up (w 0)+down (w 1)=0 ∨ 1≤up (w 0)+down (w 1) by omega with a|a <;> omega
    have z2 : down (w 2)=0 := by omega
    rcases show up (w 2)+down (w 3)=0 ∨ 1≤up (w 2)+down (w 3) by omega with a|a <;> omega
  exact even_both hu hv cop px py nx ny (double4 (force4 hu px nx a yy y2 g))
    (double4 (force4 hv py ny b' xx x2 fun j i e => (g i j (Ne.symm e)).symm))

end Ribbon
