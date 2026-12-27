import StripBottom

/-! Lifting an extremal pair to another digit band. The lowest
band can be transferred between all bases. An interior band admits
both orientations without any additional sum restrictions. -/
namespace Ribbon.Farey
open Overlap Window
set_option maxHeartbeats 6500000
variable {u v m i j n b k l a : Nat} {c d e f : Nat → Bool} {X Y Z W : Word}

theorem Top.barred (h : Top b u v X Y) (r : Range b u v) :
    Top b u v (bar b X) (bar b Y) := by
  have := r.base
  obtain ⟨c,d,w⟩ := h.fits
  exact ⟨bar_digits (by omega) _,bar_digits (by omega) _,barPrim h.dx h.px,barPrim h.dy h.py,
    _,_,complement (by omega) h.dx h.dy w⟩

theorem Band.barred (h : Band k X Y) (e : k+1<b) : Band (b-2-k) (bar b X) (bar b Y) := by
  constructor
  · intro i;unfold bar;have := h.1 i;omega
  intro i;unfold bar;have := h.2 i;omega

theorem barRise (h : Top b u v X Y) (r : Range b u v) :
    rises b u v (bar b X) (bar b Y) ↔ ¬rises b u v X Y := by
  have p := h.cross r
  dsimp only at p
  unfold rises
  by_cases z : Short b u v
  · simp only [read,ite_eq_left z,bar] at *
    have := h.dx (hole b u v);have := h.dy (hole b u v);omega
  simp only [read,ite_eq_right z,sample,bar] at *
  have := h.dx (1+2*hole b u v);have := h.dy (1+2*hole b u v);omega

theorem transfer (hb : 3≤b) (ha : 3≤a) (x : Band 0 X Y) (s : Segment a X Y c d m) :
    Segment b X Y c d m := by
  have w := followTrack ha x s
  intro i hi
  obtain ⟨p,q⟩ := w i hi
  have z := (s i hi).2.1
  have := x.1 i
  unfold Column
  rw [p] at z ⊢
  cases h : d i <;> cases k : c i <;> simp [h,k] at q z ⊢ <;> omega

def paint (k l : Nat) (X : Word) : Word := fun i => X i-k+l

theorem primPaint (p : Primitive X u) (x : ∀ i,X i=k ∨ X i=k+1) (l : Nat) :
    Primitive (paint k l X) u := by
  refine ⟨fun i => by unfold paint;rw [p.1],?_⟩
  intro t h
  apply p.2
  intro i
  have q := h i;unfold paint at q
  have := x i;have := x (i+t)
  omega

theorem Band.paint (z : Band k X Y) (l : Nat) :
    Band l (Farey.paint k l X) (Farey.paint k l Y) := by
  constructor
  · intro i;unfold Farey.paint;have := z.1 i;omega
  intro i;unfold Farey.paint;have := z.2 i;omega

theorem Top.interior (h : Top b u v X Y) (r : Range b u v) (a : Band k X Y)
    (lo : 1≤l) (hi : l+2<b) : Top b u v (paint k l X) (paint k l Y) := by
  have z := a.paint l
  obtain ⟨c,d,g⟩ := h.fits
  have w := (followTrack r.base a g).move (Z:=paint k l X) (W:=paint k l Y) (k:=k) (l:=l)
    (fun i => by unfold paint;have := a.1 i;omega)
    (fun i => by unfold paint;have := a.2 i;omega)
  refine ⟨fun i => by have := z.1 i;omega,fun i => by have := z.2 i;omega,
    primPaint h.px a.1 l,primPaint h.py a.2 l,c,d,?_⟩
  intro i t
  obtain ⟨p,q⟩ := w i t
  have := z.1 i
  unfold Column
  rw [p]
  cases h : d i <;> cases k : c i <;> simp [k] at q ⊢ <;> omega

theorem Range.someTop (r : Range b u v) : ∃ X Y, Top b u v X Y := by
  obtain ⟨X,Y,c,d,x,y,px,py,h⟩ :=
    (finiteCap r.base (by have := r.left;omega) (by have := r.right;omega) r.cop).mpr
      (Nat.le_refl _)
  exact ⟨X,Y,x,y,px,py,c,d,h⟩

theorem Range.bot (r : Range b u v) :
    (∃ X Y, Top b u v X Y ∧ Band 0 X Y) ↔ Short b u v := by
  have hb := r.base;have hu := r.left;have hv := r.right
  have a : Range 3 u v := ⟨by decide,hu,r.lt,r.cop⟩
  have z : Short 3 u v := .inl rfl
  constructor
  · rintro ⟨X,Y,h,e⟩
    obtain ⟨c,d,w⟩ := h.fits
    have t : Can 3 u v (limit b u v) :=
      ⟨X,Y,c,d,fun i => by have := e.1 i;omega,fun i => by have := e.2 i;omega,
        h.px,h.py,transfer (by decide) hb e w⟩
    have l := (threeExact hu hv r.cop).mp t
    rw [r.len] at l;unfold endAt at l
    split at l
    · assumption
    omega
  intro s
  have first : ∃ X Y, Top 3 u v X Y ∧ Band 0 X Y := by
    obtain ⟨X,Y,h⟩ := a.someTop
    obtain ⟨k,e,x⟩ := h.band a
    by_cases f : k=0
    · subst k;exact ⟨X,Y,h,x⟩
    have := x.barred e
    rw [show 3-2-k=0 by omega] at this
    exact ⟨_,_,h.barred a,this⟩
  obtain ⟨X,Y,t,g⟩ := first
  obtain ⟨c,d,w⟩ := t.fits
  rw [show limit 3 u v=limit b u v by rw [a.len,r.len,ite_eq_left s,ite_eq_left z]] at w
  exact ⟨X,Y,⟨fun i => by have := g.1 i;omega,fun i => by have := g.2 i;omega,
    t.px,t.py,c,d,transfer hb (by decide) g w⟩,g⟩

#print axioms Range.bot
end Ribbon.Farey
