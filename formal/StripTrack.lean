import StripShape

/-! For an extremal pair the carries are unique. Dropping the
inequalities on the common sums does not affect this conclusion. -/
namespace Ribbon.Farey
open Overlap Window
set_option maxHeartbeats 7000000
variable {u v m i j n b k l : Nat} {c d e f : Nat → Bool} {X Y Z W : Word}

def Track (X Y : Word) (c d : Nat → Bool) (m : Nat) :=
  ∀ i,i<m → c (i+1)=d i ∧ X i+(d (i+1)).toNat=Y i+(c i).toNat

theorem followTrack (hb : 3≤b) (a : Band k X Y) (w : Segment b X Y c d m) :
    Track X Y c d m := fun i hi => ordinary hb (a.1 i) (a.2 i) (w i hi).1

theorem Track.pair (a : Track X Y c d m) (z : Track X Y e f m) (h : i<m) :
    (c i=e i ↔ d (i+1)=f (i+1)) ∧ (c i≠e i → X i=Y i) := by
  have p := (a i h).2
  have q := (z i h).2
  cases s : c i <;> cases t : e i <;> cases l : d (i+1) <;> cases w : f (i+1) <;>
    simp [s,t,l,w] at p q ⊢ <;> omega

theorem Track.unique (r : Range b u v) (px : Primitive X u) (py : Primitive Y v)
    (hm : u*v+u+v≤m+3) (a : Track X Y c d m) (z : Track X Y e f m) :
    ∀ i,i≤m → c i=e i ∧ d i=f i := by
  have hu := r.left;have hv := r.lt
  have := Nat.mul_le_mul_right v hu
  have reach : 2*(u+v-1)≤m := by omega
  have h (t : Nat) (lt : t≤1) : c t=e t := by
    by_cases eq : c t=e t
    · exact eq
    have all (k : Nat) (w : t+2*k≤m) : c (t+2*k)≠e (t+2*k) := by
      induction k with
      | zero => simpa using eq
      | succ k ih =>
        rw [show t+2*(k+1)=t+2*k+1+1 by omega,(a _ (by omega)).1,(z _ (by omega)).1]
        exact fun g => ih (by omega) ((a.pair z (i:=t+2*k) (by omega)).1.mpr g)
    have match' (i) (l : i+1<span u+span v) : X (t+2*i)=Y (t+2*i) := by
      have : t+2*i<m := by unfold span at l;split at l <;> split at l <;> omega
      exact (a.pair z this).2 (all i (by omega))
    have no := matching (by omega) (by omega) r.cop px.1 py.1 match'
    exact (no.elim (px.varied (by omega)) (py.varied (by omega))).elim
  intro i hi
  induction i with
  | zero =>
    exact ⟨h 0 (by omega),by rw [←(a 0 (by omega)).1,←(z 0 (by omega)).1,h _ (by omega)]⟩
  | succ i ih =>
    have w := ih (by omega)
    exact ⟨((a i hi).1.trans w.2).trans (z i hi).1.symm,(a.pair z hi).1.mp w.1⟩

theorem Track.flip (a : Track X Y c d m) (lx : ∀ i,X i+Z i=k) (ly : ∀ i,Y i+W i=k) :
    Track Z W (fun i => !(c i)) (fun i => !(d i)) m := by
  intro i hi
  obtain ⟨p,q⟩ := a i hi
  have := lx i;have := ly i
  simp only [p]
  cases g : d (i+1) <;> cases j : c i <;> simp [g,j] at q ⊢ <;> omega

theorem Track.move (a : Track X Y c d m) (lx : ∀ i,X i+l=Z i+k) (ly : ∀ i,Y i+l=W i+k) :
    Track Z W c d m := by
  intro i hi
  obtain ⟨p,q⟩ := a i hi
  exact ⟨p,by have := lx i;have := ly i;omega⟩

theorem Top.unique (a : Top b u v X Y) (r : Range b u v)
    (g : Segment b X Y c d (limit b u v)) (s : Segment b X Y e f (limit b u v)) :
    ∀ i,i≤limit b u v → c i=e i ∧ d i=f i := by
  obtain ⟨_,_,q⟩ := a.band r
  exact Track.unique r a.px a.py r.enough (followTrack r.base q g) (followTrack r.base q s)

#print axioms Top.unique
end Ribbon.Farey
