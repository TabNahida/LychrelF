import QuinaryEarlier
import QuinaryTimes

/-! Exact first occurrence of every width on the short quinary orbit. -/
namespace QuinaryEarlier
open Ordinary PalEntrance
set_option maxHeartbeats 16000000
set_option maxRecDepth 32768
set_option exponentiation.threshold 262144

def entry : List Nat := [1592,1592,1592,1593,1593,1593,1594,1594,1595,1595,1596,
  1597,1597,1597,1598,1598,1598,1598,1599,1599,1600,1601]

def sample : List Nat := (List.range 88).map fun t =>
  entry[t%22]?.getD 0 + 10*(t/22)

def count (t : Nat) := sample[t]?.getD 0

theorem verified : route 5 11 (Quinary.start 0 5) sample seed = true := by decide +kernel

theorem small (i : Nat) (lt : i < 88) : width 5 (orbit 5 seed i) = count i :=
  QuinaryShort.recorded Quinary.hb verified i (by simpa [sample] using lt)

theorem periodic (t : Nat) :
    width 5 (orbit 5 seed (t+22)) = width 5 (orbit 5 seed t) + 10 := by
  by_cases early : t < 66
  · have e : ∀ i : Fin 66, count (i.val+22) = count i.val + 10 := by decide +kernel
    rw [small _ (by omega),small _ (by omega)]
    exact e ⟨t,early⟩
  · obtain ⟨s,rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_lt early)
    rw [Nat.add_assoc,WidthRay.add seed 66 (s+22),WidthRay.add seed 66 s,
        certified.2.1,width_eq Quinary.hb,width_eq Quinary.hb,
        orbit_eq Quinary.hb,orbit_eq Quinary.hb]
    exact RunInvariant.periodic Quinary.hb (Quinary.chain_ok 0) 0 s

def onset (r : Fin 10) : Nat := [0,3,6,8,10,11,14,18,20,21][r.val]'r.isLt

theorem first (r : Fin 10) (q : Nat) :
    width 5 (orbit 5 seed (onset r+22*q)) = 1592+r.val+10*q ∧
      ∀ t, t < onset r+22*q → width 5 (orbit 5 seed t) < 1592+r.val+10*q := by
  have finite : ∀ i : Fin 10, onset i < 22 ∧ count (onset i) = 1592+i.val ∧
      ∀ t : Fin 22, t.val < onset i → count t.val < 1592+i.val := by decide +kernel
  have all : ∀ t : Fin 22, count t.val ≤ 1601 := by decide +kernel
  obtain ⟨bound,hit,before⟩ := finite r
  induction q with
  | zero =>
    simp only [Nat.mul_zero,Nat.add_zero]
    refine ⟨(small _ (by omega)).trans hit,fun t lt => ?_⟩
    rw [small t (by omega)]
    exact before ⟨t,by omega⟩ lt
  | succ q ih =>
    simp only [Nat.mul_succ,← Nat.add_assoc]
    refine ⟨?_,fun t lt => ?_⟩
    · rw [periodic,ih.1]
    by_cases early : t < 22
    · rw [small t (by omega)]
      exact Nat.lt_of_le_of_lt (all ⟨t,early⟩) (by omega)
    obtain ⟨s,rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_lt early)
    rw [Nat.add_comm 22,periodic]
    have := ih.2 s (by omega)
    omega

#print axioms periodic
#print axioms first
end QuinaryEarlier
