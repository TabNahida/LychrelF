import DecimalLengthSplit

/-!
Exact maximum of the number of distinct non-root parents at
each decimal target width. Neither of the two earlier terms has
a prescribed length in these statements.
-/
namespace DecimalAncestor.Rise
open Coded
set_option maxHeartbeats 1000000

def NonrootParent (N y : Nat) :=
  0 < y ∧ y + Ordinary.rev 10 y = N ∧ ∃ x, 0 < x ∧ x + Ordinary.rev 10 x = y

theorem totalUpper {ys : List Nat} {N : Nat} (pos : 0<N) (nd : ys.Nodup)
    (all : ∀ y ∈ ys, NonrootParent N y) :
    ys.length ≤ joint (Ordinary.width 10 N) := by
  have u : (ys.map rep).Nodup :=
    List.Pairwise.map _ (fun x y ne e => ne (by rw [←valRep x,←valRep y,e])) nd
  have w := fitsWidth pos
  rw [←List.length_map (f:=rep)]
  cases l : Ordinary.width 10 N with
  | zero =>
    rw [l] at w
    obtain ⟨_,a⟩ := w
    rw [Nat.pow_zero] at a
    omega
  | succ n =>
    rw [l] at w
    apply mixedWords u w
    intro v i
    obtain ⟨y,h,rfl⟩ := List.mem_map.mp i
    obtain ⟨p,s,x,d,e⟩ := all y h
    have a : 0 < lead (rep y) := (EndpointGrowth.standard_form (by decide : 1<10) y).2 p
    exact ⟨a,by rw [repSum,s],
      alternatives (x:=rep x) ((EndpointGrowth.standard_form (by decide : 1<10) x).2 d)
        a (by rw [repSum,e,valRep])⟩

theorem totalAttained {n : Nat} (h : 0<n) :
    ∃ (N : Nat) (ys : List Nat), 0<N ∧ Ordinary.width 10 N=n ∧ ys.Nodup ∧
      ys.length=joint n ∧ (∀ y, y ∈ ys ↔ NonrootParent N y) ∧
      (∀ y ∈ ys, Ordinary.width 10 y=n) := by
  obtain ⟨N,ys,w,nd,l,m⟩ := attainable h
  have p : 0<N := by
    by_cases z : N=0
    · subst N
      have : Ordinary.width 10 0=0 := by simp [Ordinary.width]
      omega
    omega
  have ok (y : Nat) (i : y ∈ ys) : NonrootParent N y := by
    obtain ⟨a,_,b,c⟩ := (m y).mp i
    exact ⟨a,b,c⟩
  refine ⟨N,ys,p,w,nd,l,fun y => ⟨ok y,?_⟩,fun y i => ((m y).mp i).2.1⟩
  intro good
  apply Classical.byContradiction
  intro no
  have extra := totalUpper p (List.nodup_cons.mpr ⟨no,nd⟩)
    (fun u i => by
      rcases List.mem_cons.mp i with rfl|j
      · exact good
      · exact ok u j)
  rw [List.length_cons,l,w] at extra
  omega

#print axioms totalUpper
#print axioms totalAttained
end DecimalAncestor.Rise
