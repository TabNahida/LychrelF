import OrbitResidue
import QuinaryEarlyFiber
import QuinaryEarlyTimes

/-!
All strict ancestors of the first image of the short base-five example.
There are no additional ancestors of a different width or at a later time.
-/
namespace QuinaryEarlyRoots
open Ordinary Coded QuinaryEarlyFiber
set_option maxHeartbeats 16000000
set_option maxRecDepth 32768
set_option exponentiation.threshold 262144

theorem bounds : 8*5^1590 ≤ target ∧ target < 5^1592 ∧ target % 4 = 2 := by
  decide +kernel

/-- A leading 13 or more combined with a final 1 rules out growth by a digit. -/
theorem width_test {n k target : Nat}
    (a : 8*5^(k+1) ≤ target) (c : target < 5^(k+3)) (lo : target % 5 = 1)
    (hit : n + rev 5 n = target) : width 5 n = k+3 := by
  have upper : Middle.width Quinary.hb n ≤ k+3 :=
    Middle.length_limit Quinary.hb (Nat.lt_of_le_of_lt (Nat.le.intro hit) c)
  rw [width_eq Quinary.hb]
  change Middle.width Quinary.hb n = k+3
  apply Nat.le_antisymm upper
  apply Nat.le_of_not_gt
  intro short
  have len : (digits Quinary.hb n).length = k+2 := by
    have e : Middle.width Quinary.hb n = (digits Quinary.hb n).length := rfl
    apply Classical.byContradiction
    intro h
    have p := Nat.pow_le_pow_right (by decide : 0 < 5)
      (show Middle.width Quinary.hb n ≤ (k+1) by omega)
    have x := Nat.lt_of_lt_of_le (Middle.within Quinary.hb n) p
    have r : rev 5 n < 5^(k+1) := by
      rw [Ordinary.reversal Quinary.hb]
      exact Nat.lt_of_lt_of_le (EndpointGrowth.word_bound Quinary.hb _) p
    omega
  obtain ⟨d,e,m,eq,ml⟩ := ImagePairs.peel (b:=5) (n:=k) (w:=(digits Quinary.hb n).reverse)
    (by rw [List.length_reverse,len])
  have u : value (digits Quinary.hb n).reverse = n := by
    rw [value,List.reverse_reverse,(EndpointGrowth.standard_form Quinary.hb n).1]
  have form : mirrorSum (digits Quinary.hb n).reverse = target := by
    rw [mirrorSum,u,List.reverse_reverse,← reversal Quinary.hb,hit]
  rw [eq, ImagePairs.sum, ml, ImagePairs.layer] at form
  have d0 := d.isLt
  have e0 := e.isLt
  have q : d.val + e.val ≤ 6 := by
    rw [← form, Nat.add_mul_mod_self_left] at lo
    omega
  have q' := Nat.mul_le_mul_right (5^k) q
  have x := EndpointGrowth.word_bound Quinary.hb m
  have r := EndpointGrowth.word_bound Quinary.hb m.reverse
  rw [ml] at x
  rw [List.length_reverse,ml] at r
  rw [mirrorSum] at form
  rw [Nat.pow_succ] at a
  omega

theorem sourceWidth {n : Nat} (hit : n + rev 5 n = target) :
    width 5 n = 1592 :=
  width_test (k:=1589) bounds.1 bounds.2.1 (by decide +kernel) hit

theorem depth {n t : Nat} (hit : orbit 5 n t = target) : t ≤ 1 := by
  have miss : ¬ 2^2 ∣ target := by
    intro h
    have z : target % 4 = 0 := Nat.mod_eq_zero_of_dvd h
    exact (by decide : 2 ≠ 0) (bounds.2.2.symm.trans z)
  have := OrbitResidue.limit Quinary.hb (by decide : 2^2 ∣ 5-1) miss hit
  omega

theorem odd {n : Nat} (hit : n + rev 5 n = target) : n % 2 = 1 := by
  have a : orbit 5 n 1 = target := hit
  have r := OrbitResidue.residue Quinary.hb n 1
  rw [a] at r
  change target % 4 = 2*n % 4 at r
  rw [bounds.2.2] at r
  omega

theorem roots :
    ∃ g : Fin amount → Nat, Function.Injective g ∧
      (∀ i, width 5 (g i) = 1592 ∧ g i % 2 = 1 ∧ Lychrel Quinary.hb (g i) ∧
        ∀ x, x + rev 5 x ≠ g i) ∧
      (∀ n t, orbit 5 n t = target ↔
        (t = 0 ∧ n = target) ∨ (t = 1 ∧ ∃ i, g i = n)) := by
  obtain ⟨g,inj,safe,all⟩ := QuinaryEarlyFiber.exact
  refine ⟨g,inj,?_,?_⟩
  · intro i
    obtain ⟨w,h⟩ := (all (g i)).mpr ⟨i,rfl⟩
    refine ⟨w,odd h,safe i,?_⟩
    intro x e
    have t : orbit 5 x 2 = target := by
      change x + rev 5 x + rev 5 (x + rev 5 x) = target
      rw [e,h]
    exact (by decide : ¬ 2 ≤ 1) (depth t)
  · intro n t
    constructor
    · intro h
      have := depth h
      rcases (show t = 0 ∨ t = 1 by omega) with rfl | rfl
      · exact Or.inl ⟨rfl,h⟩
      · exact Or.inr ⟨rfl,(all n).mp ⟨sourceWidth h,h⟩⟩
    · rintro (⟨rfl,rfl⟩ | ⟨rfl,h⟩)
      · rfl
      · exact ((all n).mpr h).2

#print axioms depth
#print axioms roots
end QuinaryEarlyRoots
