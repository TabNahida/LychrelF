import StripLabels

/-! Each ordered pair of extremal periodic words has exactly
one label. Together with uniqueness of carries, this also counts
patterns with their boundary state included. -/
namespace Ribbon.Farey
open Overlap Window
set_option maxHeartbeats 6600000
variable {u v b k l : Nat} {X Y Z W : Word}

theorem Range.minimum (r : Range b u v) (a : Top b u v X Y) (h : Band k X Y) :
    bottomBand b u v≤k := by
  unfold bottomBand
  by_cases z : k=0
  · subst k
    rw [ite_eq_left (r.bot.mp ⟨_,_,a,h⟩)]
    exact Nat.le_refl 0
  split <;> omega

theorem Basis.same (s : Basis b u v X Y) (r : Range b u v)
    (t : Top b u v Z W) (same : rises b u v X Y ↔ rises b u v Z W) :
    ∃ i : Fin (slots b u v), Z=raised X i ∧ W=raised Y i := by
  obtain ⟨k,e,h⟩ := t.band r
  have lo := r.minimum t h
  have hi : k+2<b := by
    by_cases z : k+2<b
    · exact z
    have top : Band 0 (bar b Z) (bar b W) := by
      have := h.barred e
      rwa [show b-2-k=0 by omega] at this
    have first : Band 0 X Y := by
      have j := s.band0
      rw [bottomBand,ite_eq_left (r.bot.mp ⟨_,_,t.barred r,top⟩)] at j
      exact j
    have f := s.bottom (t.barred r) r first top
    rw [barRise t r, same] at f
    exact (by simp at f)
  obtain ⟨x,y⟩ := s.translate t r s.band0 h same
  refine ⟨⟨k-bottomBand b u v,by unfold slots;omega⟩,?_,?_⟩
  · funext i
    change Z i=X i+(k-bottomBand b u v)
    have := x i;omega
  funext i
  change W i=Y i+(k-bottomBand b u v)
  have := y i;omega

theorem Basis.all (s : Basis b u v X Y) (r : Range b u v) (t : Top b u v Z W) :
    ∃ j : Label b u v, Z=labeled X j ∧ W=labeled Y j := by
  by_cases dir : rises b u v X Y ↔ rises b u v Z W
  · obtain ⟨i,x,y⟩ := s.same r t dir
    exact ⟨⟨i,false⟩,x,y⟩
  have e : rises b u v X Y ↔ rises b u v (bar b Z) (bar b W) := by
    rw [barRise t r];grind
  obtain ⟨i,x,y⟩ := s.same r (t.barred r) e
  have rev (T : Word) (h : Digits b T) : bar b (bar b T)=T := by
    funext j;unfold bar;have := h j;omega
  refine ⟨⟨i,true⟩,?_,?_⟩
  · change Z=bar b (raised X i)
    rw [←x,rev Z t.dx]
  change W=bar b (raised Y i)
  rw [←y,rev W t.dy]

theorem exactList (r : Range b u v) :
    ∃ X Y, Basis b u v X Y ∧
      (∀ j : Label b u v, Top b u v (labeled X j) (labeled Y j)) ∧
      (∀ Z W,Top b u v Z W → ∃ j : Label b u v, Z=labeled X j ∧ W=labeled Y j) ∧
      (∀ i j : Label b u v, labeled X i=labeled X j → labeled Y i=labeled Y j → i=j) ∧
      slots b u v=(if Short b u v then b-2 else b-3) := by
  obtain ⟨X,Y,h⟩ := r.basis
  refine ⟨X,Y,h,h.topAt r,fun _ _ => h.all r,h.noDuplicates r,?_⟩
  unfold slots bottomBand
  split <;> omega

#print axioms exactList
end Ribbon.Farey
