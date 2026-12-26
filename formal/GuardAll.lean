import GuardSplice
import GuardDecimal
import SetBase2
import SetBase3

/-! Uniformly in every base, the ordinary middle cut contains the
complete digitwise order for any finite time budget. In bases two and
three we use just one palindromic start from the infinite constructions. -/
namespace Guard.Splice
open Middle (width)
open Coded Intersection
variable {b : Nat} (hb : 1 < b)

theorem of_diagonal {l r h : Nat} (source : Diagonal hb l r h) (t : Nat) :
    ∃ a : Word b, a.length = l+r+t ∧ Valid hb a t := by
  let f : Fin 0 → Bool := fun _ => false
  obtain ⟨hi,lo,ok,hit⟩ := source 0
  let w := hi f ++ lo f
  let x := value w
  have diff : Difference hb x := (hit f f).mpr rfl
  have p : 0 < x := diff.1.1
  have pal : x = Ordinary.rev b x := by
    apply Classical.byContradiction
    intro ne
    exact diff.2 ((VanLandingham.strict_iff hb).mpr ⟨diff.1,ne⟩)
  have leadPos : 0 < lead w := by
    have e := (ok f).1
    unfold w
    cases v : hi f with
    | nil => simp [v,lead] at e
    | cons d ds => simpa [v,lead] using e
  have sz : width hb x = l+r := by
    rw [width,(correct hb w leadPos).2,List.length_reverse]
    simp [w,(ok f).2.1,(ok f).2.2]
  exact ⟨front hb x t,by rw [len,sz],valid hb p pal (fun j u _ => diff.1.2 j u)⟩

theorem extend {l h t : Nat} (lt : l ≤ h)
    (source : ∀ j, ∃ a : Word b, a.length = l+j ∧ Valid hb a j) :
    ∃ a : Word b, a.length = h+t ∧ Valid hb a t := by
  obtain ⟨a,p,q⟩ := source (h+t-l)
  exact ⟨a,by omega,weaken hb q (by omega)⟩

theorem all_bases (t : Nat) : ∃ a : Word b, a.length = 82+t ∧ Valid hb a t := by
  by_cases two : b = 2
  · subst b
    exact extend hb (l:=16+17) (by decide) (of_diagonal hb SetBase2.difference)
  by_cases three : b = 3
  · subst b
    exact of_diagonal hb SetBase3.difference t
  exact ⟨Maximum.fill hb (82+t),by simp [Maximum.fill],valid_large hb (by omega) (by omega) (by omega)⟩

#print axioms Guard.Splice.of_diagonal
#print axioms Guard.Splice.all_bases
end Guard.Splice
