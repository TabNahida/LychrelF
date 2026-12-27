import QuadLayer

/-! An infinite J computation would produce a shorter one. -/
namespace Quaternary
open Coded
set_option maxHeartbeats 4000000
variable {x y z u v : Tape} {a f i j : Digit} {k m n t : Nat}


def K : Gate := ⟨0,0,1,0,1,0,0⟩

theorem noZero (h : Endless J x) (z : Head 0 x) : False := by
  obtain ⟨_,s,_⟩ := h.pop
  obtain ⟨_,_,a,_⟩ := z.move s
  rw [show moves J 0=[] by decide] at a
  contradiction

theorem headJ (h : Endless J x) : Head 1 x ∨ Head 2 x ∨ Head 3 x := by
  obtain ⟨y,s,f⟩ := h.pop
  by_cases l : 2≤x.length
  · obtain ⟨a,u,b,rfl⟩ := split x l
    obtain ⟨_,_,_,_,_,e⟩ := s.split
    have ok : ∀ a b : Digit, moves J (a.val+b.val) ≠ [] →
        a.val+b.val=1 ∨ a.val+b.val=2 ∨ a.val+b.val=3 := by decide
    rcases ok a b (List.ne_nil_of_mem e) with v|v|v
    · exact Or.inl ⟨a,u,b,rfl,v⟩
    · exact Or.inr (Or.inl ⟨a,u,b,rfl,v⟩)
    · exact Or.inr (Or.inr ⟨a,u,b,rfl,v⟩)
  rcases show x.length=0 ∨ x.length=1 by omega with e|e
  · obtain rfl := List.length_eq_zero_iff.mp e
    exact False.elim (Bool.false_ne_true s.nil.1)
  obtain ⟨a,rfl⟩ := List.length_eq_one_iff.mp e
  obtain ⟨b,t,rfl⟩ := s.one
  have r : ∀ a b : Digit, single J a=some b → J.z.val+b.val=0 := by decide
  exact False.elim (noZero f ⟨_,_,_,rfl,r a b t⟩)

theorem firstOne (s : Step J x y) (z : Head 1 x) :
    Head 3 y ∧ Step K (core x) (core y) := by
  obtain ⟨_,_,a,v,e,_⟩ := z.move s
  rw [show moves J 1=[(3,K)] by decide,List.mem_singleton] at a
  cases a
  exact ⟨v,e⟩

theorem noTwoK (s : Step K x y) (h : Head 2 y) : False := by
  by_cases l : 2≤x.length
  · obtain ⟨a,u,b,rfl⟩ := split x l
    obtain ⟨v,d,q,rfl,_,e⟩ := s.split
    rw [h.eq] at e
    have ok : ∀ a b : Digit, (moves K (a.val+b.val)).all (fun r => r.1 != 2)=true := by
      decide
    have ne := List.all_eq_true.mp (ok a b) _ e
    contradiction
  rcases show x.length=0 ∨ x.length=1 by omega with e|e
  · obtain rfl := List.length_eq_zero_iff.mp e
    exact Bool.false_ne_true s.nil.1
  obtain ⟨a,rfl⟩ := List.length_eq_one_iff.mp e
  obtain ⟨b,t,_⟩ := s.one
  exact (show ∀ a b : Digit, single K a ≠ some b by decide) a b t

def Least (x : Tape) := ∀ z, Endless J z → x.length≤z.length

theorem Least.excludes (l : Least x) (h : Endless J y) (e : y.length≤x.length+1) :
    ¬ Head 3 y := by
  intro a
  have f := l _ (strip3 (Or.inr rfl) a h)
  have g := a.length
  omega

theorem Least.two (l : Least x) (h : Endless J x) : Head 2 x := by
  rcases headJ h with a|a|a
  · obtain ⟨y,s,f⟩ := h.pop
    exact False.elim (l.excludes f (Nat.le_of_eq s.len) (firstOne s a).1)
  · exact a
  · exact False.elim (l.excludes h (by omega) a)

theorem finiteJ (h : Endless J x) : False := by
  obtain ⟨u,g,l⟩ := shortest h
  change Least u at l
  obtain ⟨v,a,f⟩ := g.pop
  obtain ⟨q,r,e,d,_⟩ := (l.two g).move a
  have ok : (moves J 2).all (fun o => o.1 ≤ 1 || o.1 == 3)=true := by decide
  have good := List.all_eq_true.mp ok _ e
  simp at good
  have one : Head 1 v := by
    rcases show q=0 ∨ q=1 ∨ q=3 by omega with rfl|rfl|rfl
    · exact False.elim (noZero f d)
    · exact d
    · exact False.elim (l.excludes f (Nat.le_of_eq a.len) d)
  obtain ⟨w,b,t⟩ := f.pop
  obtain ⟨k,o⟩ := firstOne b one
  have c := strip3 (Or.inr rfl) k t
  have len : (core w).length=u.length := by
    have := a.len
    have := b.len
    have := k.length
    omega
  have small : Least (core w) := fun z zt => Nat.le_trans (Nat.le_of_eq len) (l z zt)
  exact noTwoK o (small.two c)

end Quaternary
