import CenterLift

/-! An unsupported centre cannot be palindromic. This also
excludes palindromes after surrounding it symmetrically in width. -/
namespace DecimalObstruction
open Coded ImagePairs DecimalAncestor
set_option maxHeartbeats 2300000
variable {u v w l r : W} {x y z b n : Nat} {s t : Cut} {a c : D}

theorem closed (a : D) (inside : Arrives s v) (same : s.hi=s.lo) :
    Arrives s (wrap a v a) := by
  have r : Column s s (9*s.hi+a.val) a.val a.val := by
    have := s.bits
    unfold Column
    omega
  obtain ⟨w,l,h,_⟩ := buildStep (x:=a) (y:=a) r inside
  exact ⟨w,l,h⟩

theorem symmetric (v : W) (p : v=v.reverse) :
    ∃ s, s.hi=s.lo ∧ Arrives s v := by
  suffices ∀ n, ∀ w : W, w.length=n → w=w.reverse → ∃ s, s.hi=s.lo ∧ Arrives s w from
    this _ v rfl p
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro w l h
    match n with
    | 0 =>
      obtain rfl := List.length_eq_zero_iff.mp l
      exact ⟨.a,rfl,[],rfl,rfl⟩
    | 1 =>
      obtain ⟨a,rfl⟩ := List.length_eq_one_iff.mp l
      by_cases e : a.val%2=0
      · exact ⟨.a,rfl,(fits .a (some a)).mpr (by simp [accepts,Cut.lo,e])⟩
      · exact ⟨.b,rfl,(fits .b (some a)).mpr (by simp [accepts,Cut.lo]; omega)⟩
    | k+2 =>
      obtain ⟨a,c,u,rfl,z⟩ := peel l
      have e : wrap a u c=wrap c u.reverse a := by simpa [wrap] using h
      obtain ⟨rfl,_,eq⟩ := unwrap e
      obtain ⟨s,g,b⟩ := ih k (by omega) u z eq
      exact ⟨s,g,closed _ b g⟩

theorem middle_eq (eq : l.length=r.length)
    (p : l++v++r=(l++v++r).reverse) : v=v.reverse := by
  have d := congrArg (fun w : W => (w.drop l.length).take v.length) p
  simpa [List.reverse_append,eq.symm,List.append_assoc] using d

theorem not_pal (h : ¬ Supports v) (c : Completion v y) : y≠Ordinary.rev 10 y := by
  intro e
  obtain ⟨_,l,r,len,z⟩ := c
  have p : rep y=(rep y).reverse := by
    have g := (Ordinary.palindrome (by decide : 1<10) y).mp e
    unfold rep
    rw [List.reverse_reverse]
    exact g.symm
  rw [z] at p
  obtain ⟨s,_,a⟩ := symmetric v (middle_eq len p)
  exact h ⟨s,a⟩

def NoParent (y : Nat) := ∀ x, 0<x → x+Ordinary.rev 10 x≠y

def Blocks (v : W) := ∀ y, Completion v y → NoParent y ∧ y≠Ordinary.rev 10 y

theorem criterion (v : W) : Blocks v ↔ ¬Supports v ∧ ¬Supports v.tail := by
  constructor
  · intro b
    have h : ¬HasParent v := by
      rintro ⟨x,p,c⟩
      exact (b _ c).1 x p rfl
    exact ⟨fun a => h ((both v).mpr (.inl a)),fun a => h ((both v).mpr (.inr a))⟩
  · rintro ⟨h,g⟩ y c
    refine ⟨?_,not_pal h c⟩
    rintro x p rfl
    exact ((both v).mp ⟨x,p,c⟩).elim h g

#print axioms criterion
end DecimalObstruction
