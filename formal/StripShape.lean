import StripPattern

/-! Two extremal pairs in the same band have identical shapes or
complementary shapes. Equality at the one missing edge is recovered
by adding the pairs, or by subtracting them. -/
namespace Ribbon.Farey
open Overlap Window
set_option maxHeartbeats 6000000
variable {u v m i j n b k l : Nat} {c d : Nat → Bool} {X Y Z W : Word}

theorem Top.combine (a : Top b u v X Y) (e : Top b u v Z W) (r : Range b u v)
    (g : Nat → Nat → Nat)
    (pair : g (read b u v X (hole b u v)) (read b u v Z (hole b u v)) =
      g (read b u v Y (hole b u v)) (read b u v W (hole b u v))) :
    ∀ i j,g (X i) (Z i)=g (Y j) (W j) := by
  let L := fun i => g (X i) (Z i)
  let H := fun i => g (Y i) (W i)
  have p : Period L u := by intro i;unfold L;rw [a.px.1,e.px.1]
  have q : Period H v := by intro i;unfold H;rw [a.py.1,e.py.1]
  have t (T U : Word) (i : Nat) : read b u v (fun j => g (T j) (U j)) i =
      g (read b u v T i) (read b u v U i) := by unfold read;split <;> rfl
  have agree (i) (lt : i+1<u+v) : read b u v L i=read b u v H i := by
    unfold L H
    rw [t,t]
    by_cases z : i=hole b u v
    · rw [z];exact pair
    rw [a.patch r i lt z,e.patch r i lt z]
  have hu := r.left;have hv := r.right
  have s := r.unreadX p (common (by omega) r.cop (r.readX p) (r.readY q) agree)
  have f := r.unreadY q (common (by omega) r.cop.symm (r.readY q) (r.readX p)
    (fun i hi => (agree i (by omega)).symm))
  have o := agree 0 (by omega)
  have lt : L 0=H 0 := by
    by_cases z : Short b u v
    · simpa only [read,ite_eq_left z] using o
    simp only [read,ite_eq_right z,sample] at o
    exact (s _).symm.trans (o.trans (f _))
  intro i j
  exact (s i).trans (lt.trans (f j).symm)

def rises (b u v : Nat) (X Y : Word) :=
  read b u v X (hole b u v)<read b u v Y (hole b u v)

def Band (k : Nat) (X Y : Word) :=
  (∀ i,X i=k ∨ X i=k+1) ∧ (∀ j,Y j=k ∨ Y j=k+1)

theorem Top.band (a : Top b u v X Y) (r : Range b u v) : ∃ k, k+1<b ∧ Band k X Y := by
  obtain ⟨t,x,y⟩ := a.narrowed r
  have := r.left
  obtain ⟨i,ne⟩ := differs (a.px.varied (by omega))
  have := x i;have := x (i+1);have := a.dx i;have := a.dx (i+1)
  exact ⟨t,by omega,x,y⟩

theorem Top.translate (a : Top b u v X Y) (e : Top b u v Z W) (r : Range b u v)
    (x : Band k X Y) (z : Band l Z W) (same : rises b u v X Y ↔ rises b u v Z W) :
    (∀ i,X i+l=Z i+k) ∧ (∀ i,Y i+l=W i+k) := by
  have p := a.cross r
  have q := e.cross r
  unfold rises at same
  dsimp only at p q
  have dd (T : Word) (h : Digits b T) (i) : read b u v T i<b := by
    unfold read;split
    · exact h _
    exact h _
  have g := a.combine e r (fun t s => t+b-s) (by
    have := dd _ e.dx (hole b u v)
    have := dd _ e.dy (hole b u v)
    omega)
  have all (i j) : X i+W j=Y j+Z i := by
    have := g i j
    have := e.dx i;have := e.dy j
    omega
  have := r.left
  obtain ⟨i,ne⟩ := differs (a.px.varied (by omega))
  have ref : Y 0+l=W 0+k := by
    have := all i 0;have := all (i+1) 0
    have := x.1 i;have := x.1 (i+1);have := z.1 i;have := z.1 (i+1)
    omega
  constructor
  · intro j;have := all j 0;omega
  intro j;have := all i j;have := all i 0;omega

theorem Top.opposite (a : Top b u v X Y) (e : Top b u v Z W) (r : Range b u v)
    (x : Band k X Y) (z : Band l Z W) (opp : ¬(rises b u v X Y ↔ rises b u v Z W)) :
    (∀ i,X i+Z i=k+l+1) ∧ (∀ i,Y i+W i=k+l+1) := by
  have p := a.cross r
  have q := e.cross r
  unfold rises at opp
  dsimp only at p q
  have g := a.combine e r (·+·) (by omega)
  have := r.left
  obtain ⟨i,ne⟩ := differs (a.px.varied (by omega))
  have ref : Y 0+W 0=k+l+1 := by
    have := g i 0;have := g (i+1) 0
    have := x.1 i;have := x.1 (i+1);have := z.1 i;have := z.1 (i+1)
    omega
  exact ⟨fun j => (g j 0).trans ref,fun j => (g i j).symm.trans ((g i 0).trans ref)⟩

#print axioms Top.translate
#print axioms Top.opposite
end Ribbon.Farey
