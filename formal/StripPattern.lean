import StripPatch

/-! At maximal length every pair of periodic words has the same
relative digit pattern, up to reversing both digit orders. -/
namespace Ribbon.Farey
open Overlap Window
set_option maxHeartbeats 7000000
variable {u v m i j n b w : Nat} {c d : Nat → Bool} {X Y Z W : Word}

def Short (b u v : Nat) := b=3 ∨ 2 ∣ u*v
instance (b u v) : Decidable (Short b u v) := by unfold Short;infer_instance

def read (b u v : Nat) (X : Word) : Word :=
  if Short b u v then X else sample 1 X

def hole (b u v : Nat) := if Short b u v then u+v-3 else u+v-2

structure Top (b u v : Nat) (X Y : Word) : Prop where
  dx : Digits b X
  dy : Digits b Y
  px : Primitive X u
  py : Primitive Y v
  fits : ∃ c d, Segment b X Y c d (limit b u v)

structure Range (b u v : Nat) : Prop where
  base : 3≤b
  left : 3≤u
  lt : u<v
  cop : Nat.Coprime u v

theorem Range.right (r : Range b u v) : 3≤v := by have := r.left;have := r.lt;omega

theorem Range.len (r : Range b u v) :
    limit b u v=if Short b u v then u*v+u+v-3 else u*v+2*(u+v)-3 := by
  have := r.left;have := r.right
  simp [limit,Short,show u≠2 by omega,show v≠2 by omega]

theorem Range.enough (r : Range b u v) : u*v+u+v≤limit b u v+3 := by
  have := r.left;have := r.right;rw [r.len];split <;> omega

theorem Range.odd (_r : Range b u v) (z : ¬Short b u v) : ¬2 ∣ u ∧ ¬2 ∣ v :=
  ⟨fun e => z (.inr (Nat.dvd_mul_right_of_dvd e v)),
   fun e => z (.inr (Nat.dvd_mul_left_of_dvd e u))⟩

theorem Top.narrowed (a : Top b u v X Y) (r : Range b u v) : Consecutive X Y := by
  obtain ⟨c,d,s⟩ := a.fits
  have := r.enough;have := r.left;have := r.right;have := r.base
  by_cases e : b=3
  · subst b;exact threeLetters r.left r.right r.cop a.px a.py a.dx a.dy s r.enough
  exact narrow (by omega) (by omega) (by omega) r.cop a.px.1 a.py.1 a.dx a.dy
    (a.px.varied (by omega)) (a.py.varied (by omega)) s (by omega)

theorem Range.readX (r : Range b u v) (p : Period X u) : Period (read b u v X) u := by
  unfold read
  split
  · exact p
  rename_i e
  simpa only [span,ite_eq_right (r.odd e).1] using spaced 1 p

theorem Range.readY (r : Range b u v) (p : Period Y v) : Period (read b u v Y) v := by
  unfold read
  split
  · exact p
  rename_i e
  simpa only [span,ite_eq_right (r.odd e).2] using spaced 1 p

theorem Range.unreadX (r : Range b u v) (p : Period X u) (h : FlatWord (read b u v X)) :
    FlatWord X := by
  unfold read at h
  split at h
  · exact h
  rename_i e;exact oddFlat (r.odd e).1 p h

theorem Range.unreadY (r : Range b u v) (p : Period Y v) (h : FlatWord (read b u v Y)) :
    FlatWord Y := by
  unfold read at h
  split at h
  · exact h
  rename_i e;exact oddFlat (r.odd e).2 p h

theorem Top.patch (a : Top b u v X Y) (r : Range b u v) :
    Missing u v (hole b u v) (read b u v X) (read b u v Y) := by
  obtain ⟨c,d,s⟩ := a.fits
  have hb := r.base;have hu := r.left;have hv := r.right
  by_cases z : Short b u v
  · simp only [read,hole,ite_eq_left z]
    exact shortPatch hb hu r.lt r.cop z a.px a.py a.dx a.dy (a.narrowed r) s r.enough
  simp only [read,hole,ite_eq_right z]
  have p : Period X (u*v) := fun t => congruent a.px.1 t v
  have q : Period Y (u*v) := by rw [Nat.mul_comm];exact fun t => congruent a.py.1 t u
  have hm := r.len
  rw [ite_eq_right z] at hm
  have matchAll (t : Nat) (ne : c t≠c (t+u*v)) (k : Nat)
      (l : t+2*k+u*v<limit b u v) : X (t+2*k)=Y (t+2*k) := by
    have g : c (t+2*k)≠c (t+2*k+u*v) := by
      induction k with
      | zero => simpa using ne
      | succ k ih =>
        have j := offset hb p q a.dx a.dy s (t+2*k) (by omega)
        have y := offset hb p q a.dx a.dy s (t+2*k+1) (by omega)
        rw [show t+2*(k+1)=t+2*k+1+1 by omega]
        exact fun w => ih (by omega) (j.1.mpr (y.2.1.mpr w))
    exact (offset hb p q a.dx a.dy s (t+2*k) l).2.2 g
  have nx := a.px.varied (by omega)
  have ny := a.py.varied (by omega)
  have first : c 0=c (u*v) := by
    by_cases e : c 0=c (u*v)
    · exact e
    have t := matching (by omega) (by omega) r.cop a.px.1 a.py.1 (r:=0)
      (fun i hi => matchAll 0 (by simpa using e) i (by unfold span at hi;split at hi <;> split at hi <;> omega))
    exact (t.elim nx ny).elim
  have g := openEnds hb (by omega) (by omega) r.cop a.px.1 a.py.1
    a.dx a.dy nx ny s (by omega)
  have e := (offset hb p q a.dx a.dy s 0 (by omega)).2.1
  simp only [Nat.zero_add] at e
  intro i hi x
  exact matchAll 1 (fun l => g ⟨first,e.mpr l⟩) i (by omega)

theorem Top.cross (a : Top b u v X Y) (r : Range b u v) :
    let i := hole b u v
    read b u v X i+1=read b u v Y i ∨ read b u v Y i+1=read b u v X i := by
  have hu := r.left
  have n : read b u v X (hole b u v) ≠ read b u v Y (hole b u v) := by
    intro e
    apply a.px.varied (by omega)
    apply r.unreadX a.px.1
    apply common (by omega) r.cop (r.readX a.px.1) (r.readY a.py.1)
    intro i t
    by_cases x : i=hole b u v
    · rw [x,e]
    exact a.patch r i t x
  obtain ⟨k,l,t⟩ := a.narrowed r
  dsimp only
  by_cases sh : Short b u v
  · simp only [read,ite_eq_left sh] at n ⊢
    have := l (hole b u v);have := t (hole b u v);omega
  simp only [read,ite_eq_right sh,sample] at n ⊢
  have := l (1+2*hole b u v);have := t (1+2*hole b u v);omega

#print axioms Top.patch
end Ribbon.Farey
