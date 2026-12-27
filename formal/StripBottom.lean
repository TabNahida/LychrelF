import StripTrack

/-! Only one orientation can touch the bottom edge. Two orientations
would impose incompatible carries at an aligned pair of rises. -/
namespace Ribbon.Farey
open Overlap Window
set_option maxHeartbeats 7000000
variable {u v m i j n b k l : Nat} {c d e f : Nat → Bool} {X Y Z W : Word}

theorem rising (hu : 2≤u) (px : Primitive X u) (x : ∀ i,X i=0 ∨ X i=1) :
    ∃ i,X i=0 ∧ X (i+1)=1 := by
  apply Classical.byContradiction
  intro no
  have fall (i : Nat) : X (i+1)≤X i := by
    have f : ¬(X i=0 ∧ X (i+1)=1) := fun a => no ⟨i,a⟩
    have := x i;have := x (i+1);omega
  have down (i j : Nat) : X (i+j)≤X i := by
    induction j with
    | zero => exact Nat.le_refl _
    | succ j ih => exact Nat.le_trans (fall (i+j)) ih
  obtain ⟨i,neq⟩ := differs (px.varied hu)
  have a := down (i+1) (u-1)
  rw [show i+1+(u-1)=i+u by omega,px.1] at a
  have := fall i;omega

theorem align (hu : 2≤u) (hv : 2≤v) (cop : Nat.Coprime u v)
    (px : Primitive X u) (py : Primitive Y v) (a : Band 0 X Y) :
    ∃ t, t<u*v ∧ X (t+1)=0 ∧ X (t+2)=1 ∧ Y t=0 ∧ Y (t+1)=1 := by
  obtain ⟨i,x0,x1⟩ := rising hu px a.1
  obtain ⟨j,y0,y1⟩ := rising hv py a.2
  let R := fun i j => ∃ t, t<u*v ∧ t%u=i ∧ t%v=j
  have s : Period (fun i => i%u) u := fun i => Nat.add_mod_right i u
  have z : Period (fun i => i%v) v := fun i => Nat.add_mod_right i v
  obtain ⟨t,l,k,w⟩ := every (R:=R) (by omega) (by omega) cop s z
    (fun i h => ⟨i,h,rfl,rfl⟩) (i+u-1) j
  have ex (d : Nat) : X (t+1+d)=X (i+d) := by
    rw [show t+1+d=t+(1+d) by omega,←periodic_mod px.1,
        ←Nat.mod_add_mod,k,Nat.mod_add_mod,periodic_mod px.1,
        show i+u-1+(1+d)=i+d+u by omega,px.1]
  have ey (d : Nat) : Y (t+d)=Y (j+d) := by
    rw [←periodic_mod py.1,←Nat.mod_add_mod,w,Nat.mod_add_mod,periodic_mod py.1]
  exact ⟨t,l,(ex 0).trans x0,(ex 1).trans x1,(ey 0).trans y0,(ey 1).trans y1⟩

theorem Top.bottom (a : Top b u v X Y) (z : Top b u v Z W) (r : Range b u v)
    (l : Band 0 X Y) (j : Band 0 Z W) :
    rises b u v X Y ↔ rises b u v Z W := by
  apply Classical.byContradiction
  intro opp
  have hu := r.left;have hv := r.lt;have := r.enough
  obtain ⟨t,le,x0,x1,y0,y1⟩ := align (by omega) (by omega) r.cop a.px a.py l
  obtain ⟨xx,yy⟩ := a.opposite z r l j opp
  obtain ⟨c,d,s⟩ := a.fits
  obtain ⟨e,f,g⟩ := z.fits
  have h := followTrack r.base l s
  have w := followTrack r.base j g
  have symm := Track.unique r z.px z.py r.enough w (h.flip xx yy)
  have p := h (t+1) (by omega)
  have q := h (t+2) (by omega)
  have mid := p.2
  rw [x0,y1] at mid
  have c0 : c (t+1)=false ∧ d (t+2)=true := by
    cases a : c (t+1) <;> cases e : d (t+2) <;> simp [a,e] at mid ⊢
  have v0 := (s t (by omega)).1
  have v1 := (s t (by omega)).2.1
  unfold Column at v0
  rw [y0,←(h t (by omega)).1,c0.1] at v0
  rw [c0.1] at v1
  have low : c (t+2)=false := by
    rw [p.1]
    cases e : d (t+1) <;> simp [e] at v0 v1 ⊢ <;> omega
  have hi : c (t+3)=true := q.1.trans c0.2
  have t0 : Z (t+2)=0 := by have := xx (t+2);omega
  have f0 := (g (t+2) (by omega)).2.1
  rw [(symm (t+2) (by omega)).1,(symm (t+3) (by omega)).1,hi,low,t0] at f0
  simp at f0

#print axioms Top.bottom
end Ribbon.Farey
