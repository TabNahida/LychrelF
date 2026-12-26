import QuinarySpan
import QuinaryBasinMin
import QuinaryTimes

/-! The first seven steps precede the stable growth schedule. -/
namespace QuinarySpan
open Ordinary PalEntrance
set_option maxHeartbeats 16000000
set_option maxRecDepth 32768
set_option exponentiation.threshold 262144

def entry : List Nat := [1593,1593,1594,1594,1595,1595,1596,1597,1597,1597,1598,
  1598,1598,1598,1599,1599,1600,1601,1602,1602,1602,1603]

def sample : List Nat := [1590,1590,1590,1591,1591,1592,1592] ++
  (List.range 84).map fun t => entry[t%22]?.getD 0 + 10*(t/22)

def count (t : Nat) := sample[t]?.getD 0

theorem verified : route 5 11 (Quinary.start 0 5) sample seed = true := by decide +kernel

theorem small (i : Nat) (lt : i < 91) : width 5 (orbit 5 seed i) = count i :=
  QuinaryShort.recorded Quinary.hb verified i (by rw [show sample.length = 91 by decide +kernel]; exact lt)

theorem periodic (t : Nat) (ok : 7 ≤ t) :
    width 5 (orbit 5 seed (t+22)) = width 5 (orbit 5 seed t) + 10 := by
  by_cases early : t < 69
  · have e : ∀ i : Fin 69, 7 ≤ i.val → count (i.val+22) = count i.val + 10 := by decide +kernel
    rw [small _ (by omega),small _ (by omega)]
    exact e ⟨t,early⟩ ok
  · obtain ⟨s,rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_lt early)
    rw [Nat.add_assoc,WidthRay.add seed 69 (s+22),WidthRay.add seed 69 s,
        certified.2.1,width_eq Quinary.hb,width_eq Quinary.hb,
        orbit_eq Quinary.hb,orbit_eq Quinary.hb]
    exact RunInvariant.periodic Quinary.hb (Quinary.chain_ok 0) 0 s

theorem sharp : width 5 (orbit 5 seed (6+22)) ≠ width 5 (orbit 5 seed 6) + 10 := by
  rw [small _ (by omega), small _ (by omega)]
  decide +kernel

def startTime (r : Fin 4) : Nat := [0,3,5,7][r.val]'r.isLt

theorem initial (r : Fin 4) :
    width 5 (orbit 5 seed (startTime r)) = 1590+r.val ∧
      ∀ t, t < startTime r → width 5 (orbit 5 seed t) < 1590+r.val := by
  have finite : ∀ i : Fin 4, startTime i < 9 ∧ count (startTime i) = 1590+i.val ∧
      ∀ t : Fin 9, t.val < startTime i → count t.val < 1590+i.val := by decide +kernel
  obtain ⟨bound,hit,before⟩ := finite r
  refine ⟨(small _ (by omega)).trans hit,fun t lt => ?_⟩
  rw [small t (by omega)]
  exact before ⟨t,by omega⟩ lt

def onset (r : Fin 10) : Nat := [9,11,13,14,17,21,23,24,25,28][r.val]'r.isLt

theorem first (r : Fin 10) (q : Nat) :
    width 5 (orbit 5 seed (onset r+22*q)) = 1594+r.val+10*q ∧
      ∀ t, t < onset r+22*q → width 5 (orbit 5 seed t) < 1594+r.val+10*q := by
  have finite : ∀ i : Fin 10, 9 ≤ onset i ∧ onset i < 31 ∧ count (onset i) = 1594+i.val ∧
      ∀ t : Fin 31, t.val < onset i → count t.val < 1594+i.val := by decide +kernel
  have all : ∀ t : Fin 31, count t.val ≤ 1603 := by decide +kernel
  obtain ⟨base,bound,hit,before⟩ := finite r
  induction q with
  | zero =>
    simp only [Nat.mul_zero,Nat.add_zero]
    refine ⟨(small _ (by omega)).trans hit,fun t lt => ?_⟩
    rw [small t (by omega)]
    exact before ⟨t,by omega⟩ lt
  | succ q ih =>
    simp only [Nat.mul_succ,← Nat.add_assoc]
    refine ⟨?_,fun t lt => ?_⟩
    · rw [periodic _ (by omega),ih.1]
    by_cases early : t < 31
    · rw [small t (by omega)]
      exact Nat.lt_of_le_of_lt (all ⟨t,early⟩) (by omega)
    obtain ⟨s,rfl⟩ := Nat.exists_eq_add_of_le (show 22 ≤ t by omega)
    rw [Nat.add_comm 22,periodic _ (by omega)]
    have := ih.2 s (by omega)
    omega

#print axioms sharp
#print axioms initial
#print axioms periodic
#print axioms first
end QuinarySpan
