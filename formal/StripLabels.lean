import StripBands

/-! A canonical list of the extremal pairs. Start with one pair on
the lowest allowed band, add the same offset to both words, and
optionally complement the two words. -/
namespace Ribbon.Farey
open Overlap Window
set_option maxHeartbeats 6000000
variable {u v b k l : Nat} {X Y Z W : Word}

def bottomBand (b u v : Nat) := if Short b u v then 0 else 1

def slots (b u v : Nat) := b-2-bottomBand b u v

abbrev Label (b u v : Nat) := Fin (slots b u v) × Bool

def raised (X : Word) (n : Nat) : Word := fun i => X i+n

def labeled (X : Word) (j : Label b u v) : Word :=
  if j.2 then bar b (raised X j.1.val) else raised X j.1.val

structure Basis (b u v : Nat) (X Y : Word) : Prop extends Top b u v X Y where
  band0 : Band (bottomBand b u v) X Y

theorem Range.basis (r : Range b u v) : ∃ X Y,Basis b u v X Y := by
  by_cases z : Short b u v
  · obtain ⟨X,Y,h,a⟩ := r.bot.mpr z
    exact ⟨X,Y,h,by simpa [bottomBand,z] using a⟩
  have := r.base
  have g : b≠3 := fun e => z (.inl e)
  obtain ⟨X,Y,h⟩ := r.someTop
  obtain ⟨k,_,a⟩ := h.band r
  exact ⟨_,_,h.interior r a (l:=1) (by decide) (by omega),
    by simpa [bottomBand,z] using a.paint 1⟩

theorem Basis.lifted (s : Basis b u v X Y) (r : Range b u v) (n : Fin (slots b u v)) :
    Top b u v (raised X n) (raised Y n) := by
  by_cases e : n.val=0
  · rw [e];exact s.toTop
  have move (T : Word) (a : ∀ i,T i=bottomBand b u v ∨ T i=bottomBand b u v+1) :
      paint (bottomBand b u v) (bottomBand b u v+n.val) T=raised T n.val := by
    funext i;unfold paint raised;have := a i;omega
  have t := n.isLt
  unfold slots at t
  have h := s.interior r s.band0 (l:=bottomBand b u v+n.val) (by omega) (by omega)
  rwa [move X s.band0.1,move Y s.band0.2] at h

theorem Basis.topAt (s : Basis b u v X Y) (r : Range b u v) (j : Label b u v) :
    Top b u v (labeled X j) (labeled Y j) := by
  have h := s.lifted r j.1
  unfold labeled
  split
  · exact h.barred r
  exact h

theorem riseAdd (X Y : Word) (n : Nat) :
    rises b u v (raised X n) (raised Y n) ↔ rises b u v X Y := by
  unfold rises read;split
  · unfold raised;omega
  unfold sample raised;omega

theorem Basis.direction (s : Basis b u v X Y) (r : Range b u v) (j : Label b u v) :
    rises b u v (labeled X j) (labeled Y j) ↔
      if j.2 then ¬rises b u v X Y else rises b u v X Y := by
  unfold labeled
  split
  · rw [barRise (s.lifted r j.1) r,riseAdd]
  exact riseAdd X Y j.1

theorem Basis.noDuplicates (s : Basis b u v X Y) (r : Range b u v)
    (i j : Label b u v) (x : labeled X i=labeled X j) (y : labeled Y i=labeled Y j) :
    i=j := by
  have g := s.direction r i
  rw [x,y,s.direction r j] at g
  have f : i.2=j.2 := by
    cases a : i.2 <;> cases h : j.2 <;> simp [a,h] at g ⊢
  apply Prod.ext _ f
  have a : raised X i.1=raised X j.1 := by
    unfold labeled at x
    rw [f] at x
    split at x
    · have w := (s.lifted r i.1).dx
      have v := (s.lifted r j.1).dx
      funext k
      have l := congrFun x k
      unfold bar at l;have := w k;have := v k;omega
    exact x
  apply Fin.ext
  have := congrFun a 0
  unfold raised at this;omega

#print axioms Basis.noDuplicates
end Ribbon.Farey
