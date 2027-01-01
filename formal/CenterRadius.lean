import CenterWords

/-! The bound of three added digits on each side is best possible. -/
namespace DecimalObstruction
open Coded ImagePairs DecimalAncestor
set_option maxHeartbeats 3600000
set_option maxRecDepth 10000
variable {u v w : W} {x y z b n k i j : Nat} {a c : D}

theorem only_zero (s : Cut) (ok : Arrives s [0,0,0]) : s=.a := by
  have test : state [0,0,0] s=true := (scan_ok _ _ (Nat.le_refl _) s).mpr ok
  revert test
  cases s <;> decide +kernel

theorem nine (s : Cut) (d : D) (ok : Arrives s (wrap 9 [0,0,0] d)) : s=.a := by
  obtain ⟨t,q,rule,rest⟩ := peelStep ok
  have ht := only_zero t rest
  subst t
  have val : (9:D).val=9 := rfl
  cases s <;> simp only [Column,Cut.hi,Cut.lo,val] at rule <;> first | rfl | omega

theorem two (w : W) (h : w.length=2) : ∃ a b : D, w=[a,b] := by
  cases w with
  | nil => contradiction
  | cons a w =>
    have q : w.length=1 := by simp at h; exact h
    obtain ⟨b,rfl⟩ := List.length_eq_one_iff.mp q
    exact ⟨a,b,rfl⟩

theorem tight : Within [9,0,0,0] 3 ∧ ¬ Within [9,0,0,0] 2 := by
  constructor
  · apply radius
    right
    exact ⟨.a,(scan_ok _ _ (Nat.le_refl _) .a).mp (by decide +kernel)⟩
  rintro ⟨x,_,⟨p,l,r,eq,e⟩,len⟩
  rcases paths x p with a|⟨w,h,k⟩
  · rw [e] at a
    obtain ⟨s,u⟩ := inward eq a
    have z : live (state [9,0,0,0])=false := by decide +kernel
    have pos : live (state [9,0,0,0])=true :=
      (support (scan_ok _ _ (Nat.le_refl _))).mp ⟨s,u⟩
    simp [z] at pos
  rw [e] at len h
  simp only [List.length_append,List.length_cons,List.length_nil] at len
  have split : l.length=0 ∨ l.length=1 ∨ l.length=2 := by omega
  rcases split with f|f|f
  · obtain rfl := List.length_eq_zero_iff.mp f
    have ne : (9:D)≠1 := by decide
    exact ne (List.cons.inj h).1
  · obtain ⟨a,rfl⟩ := List.length_eq_one_iff.mp f
    obtain ⟨b,rfl⟩ := List.length_eq_one_iff.mp (eq.symm.trans f)
    have hw : wrap 9 [0,0,0] b=w := (List.cons.inj h).2
    rw [←hw] at k
    cases nine _ _ k
  · obtain ⟨a,b,rfl⟩ := two _ f
    obtain ⟨c,d,rfl⟩ := two _ (eq.symm.trans f)
    have hw : wrap b (wrap 9 [0,0,0] c) d=w := (List.cons.inj h).2
    rw [←hw] at k
    obtain ⟨s,q,rule,inside⟩ := peelStep k
    have := nine _ _ inside
    subst s
    simp only [Column,Cut.hi,Cut.lo] at rule
    omega

#print axioms tight
end DecimalObstruction
