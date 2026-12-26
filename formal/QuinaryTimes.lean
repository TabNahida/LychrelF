import QuinaryShort

/-! Exact first occurrence of every width on the short quinary orbit. -/
namespace QuinaryShort
open Ordinary PalEntrance
set_option maxHeartbeats 16000000
set_option maxRecDepth 32768
set_option exponentiation.threshold 262144

theorem recorded {b x y d : Nat} (hb : 1 < b) {ws : List Nat}
    (ok : route b d y ws x = true) (i : Nat) (lt : i < ws.length) :
    width b (orbit b x i) = ws[i]?.getD 0 := by
  induction ws generalizing x i with
  | nil => simp at lt
  | cons w ws ih =>
    simp only [route,Bool.and_eq_true] at ok
    have ⟨_,sz,r⟩ := sized_ok hb ok.1.1
    cases i with
    | zero => exact sz
    | succ i =>
      rw [VanLandingham.shift,r]
      exact ih ok.2 i (by simpa using lt)

def entry : List Nat := [1595,1595,1596,1597,1597,1597,1598,1598,1598,1598,1599,
  1599,1600,1601,1602,1602,1602,1603,1603,1603,1604,1604]

def sample : List Nat := (List.range 80).map fun t =>
  entry[t%22]?.getD 0 + 10*(t/22)

def count (t : Nat) := sample[t]?.getD 0

theorem verified : route 5 11 (Quinary.start 0 5) sample seed = true := by decide +kernel

theorem small (i : Nat) (lt : i < 80) : width 5 (orbit 5 seed i) = count i :=
  recorded Quinary.hb verified i (by simpa [sample] using lt)

theorem periodic (t : Nat) :
    width 5 (orbit 5 seed (t+22)) = width 5 (orbit 5 seed t) + 10 := by
  by_cases early : t < 58
  · have e : ∀ i : Fin 58, count (i.val+22) = count i.val + 10 := by decide +kernel
    rw [small _ (by omega),small _ (by omega)]
    exact e ⟨t,early⟩
  · obtain ⟨s,rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_lt early)
    rw [Nat.add_assoc,WidthRay.add seed 58 (s+22),WidthRay.add seed 58 s,
        certified.2.1,width_eq Quinary.hb,width_eq Quinary.hb,
        orbit_eq Quinary.hb,orbit_eq Quinary.hb]
    exact RunInvariant.periodic Quinary.hb (Quinary.chain_ok 0) 0 s

def onset (r : Fin 10) : Nat := [0,2,3,6,10,12,13,14,17,20][r.val]'r.isLt

theorem first (r : Fin 10) (q : Nat) :
    width 5 (orbit 5 seed (onset r+22*q)) = 1595+r.val+10*q ∧
      ∀ t, t < onset r+22*q → width 5 (orbit 5 seed t) < 1595+r.val+10*q := by
  have finite : ∀ i : Fin 10, onset i < 22 ∧ count (onset i) = 1595+i.val ∧
      ∀ t : Fin 22, t.val < onset i → count t.val < 1595+i.val := by decide +kernel
  have all : ∀ t : Fin 22, count t.val ≤ 1604 := by decide +kernel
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
end QuinaryShort
