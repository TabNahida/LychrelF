import MidSpacing
import MidCharts

/-!
The complete set of initial digit strings giving the fifth, sixth,
seventh and eighth decimal records. Consecutive copies of 151 must be
separated by at least one zero. In Gaps d k all nonzero digits are d
and the distance between two of them is at least k.
-/
namespace FourPhase.Middle
open Orbit Prefix Early

theorem classification {C : Chart} {n : Nat} (p : 0 < n) (h : hit n = 1)
    (ok : C.Cert) (d : C.w.all (· < 4) = true) :
    Plays n C.w ↔ Blocks C.pat (x n) := by
  rw [← path_iff p d]
  unfold Path
  rw [double h]
  have g (j : Nat) : x n j < 10 := small ..
  exact ⟨Chart.project ok g,Chart.lift ok g⟩

def Fifth (n : Nat) :=
  hit n = 1 ∧ (Gaps 5 2 (x n) ∨ Gaps 1 2 (x n))
def Sixth (n : Nat) :=
  hit n = 1 ∧ Tiled [1,5,1,0] (x n)
def Seventh (n : Nat) :=
  hit n = 1 ∧ (Gaps 4 4 (x n) ∨ Gaps 2 3 (x n) ∨ Gaps 1 3 (x n))
def Eighth (n : Nat) :=
  hit n = 1 ∧ (Gaps 2 4 (x n) ∨ Gaps 1 3 (x n))

theorem five_to_eight {n : Nat} (p : 0 < n) :
    (visits n 5 = 5 ↔ Fifth n) ∧ (visits n 7 = 6 ↔ Sixth n) ∧
    (visits n 9 = 7 ↔ Seventh n) ∧ (visits n 10 = 8 ↔ Eighth n) := by
  obtain ⟨a,b,c,d⟩ := plans p
  rw [a,b,c,d]
  refine ⟨and_congr_right fun h => ?_,and_congr_right fun h => ?_,
          and_congr_right fun h => ?_,and_congr_right fun h => ?_⟩
  · simp only [permits,v5,List.mem_cons,List.not_mem_nil,or_false,exists_eq_or_imp,exists_eq_left]
    exact or_congr
      ((classification p h valid1 (by decide)).trans (spaced p h 5 1))
      ((classification p h valid2 (by decide)).trans (spaced p h 1 1))
  · simp only [permits,v6,List.mem_singleton,exists_eq_left]
    exact (classification p h valid3 (by decide)).trans
      ⟨from_blocks (by decide),to_blocks (by decide)⟩
  · simp only [permits,v7,List.mem_cons,List.not_mem_nil,or_false,exists_eq_or_imp,exists_eq_left]
    exact or_congr
      ((classification p h valid4 (by decide)).trans (spaced p h 4 3))
      (or_congr ((classification p h valid5 (by decide)).trans (spaced p h 2 2))
                ((classification p h valid6 (by decide)).trans (spaced p h 1 2)))
  · simp only [permits,v8,List.mem_cons,List.not_mem_nil,or_false,exists_eq_or_imp,exists_eq_left]
    exact or_congr
      ((classification p h valid7 (by decide)).trans (spaced p h 2 3))
      ((classification p h valid8 (by decide)).trans (spaced p h 1 2))

theorem after_one {n : Nat} (p : 0 < n) :
    (hits n 6 = 5 ↔ Fifth (next n)) ∧ (hits n 8 = 6 ↔ Sixth (next n)) ∧
    (hits n 10 = 7 ↔ Seventh (next n)) ∧ (hits n 11 = 8 ↔ Eighth (next n)) := by
  rw [← passed (n:=n) 5,← passed (n:=n) 7,← passed (n:=n) 9,← passed (n:=n) 10]
  exact five_to_eight (by unfold next; omega)

#print axioms FourPhase.Middle.classification
#print axioms FourPhase.Middle.five_to_eight
#print axioms FourPhase.Middle.after_one
end FourPhase.Middle
